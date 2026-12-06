module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21543.Model
public import Papers.arxiv_2506_21543.RiskAndLikelihood

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Net
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Spectral Tests for Detecting Weighted Hidden Cliques

This module formalizes the polynomial-time spectral tests and their non-asymptotic and asymptotic
risk bounds for detecting a weighted hidden clique under bounded support with distinct means and
under known densities (or a known separation subset).

## Main declarations

- **Spectral test and bounded-mean threshold**:
  `spectralTest`, `spectralTest_def`, `spectralTest_eq_true_iff`, `spectralTest_eq_false_iff`,
  `measurable_spectralTest`, `spectralBddThreshold`, `spectralBddThreshold_def`.
- **Indicator weight transform and density spectral test**:
  `indicatorWeights`, `indicatorWeights_def`, `measurable_indicatorWeights`,
  `densitySpectralTest`, `densitySpectralTest_def`, `densitySpectralTest_eq_true_iff`,
  `densitySpectralTest_eq_false_iff`, `measurable_densitySpectralTest`.
- **Spectral detection with bounded support and distinct means**:
  `nullMeasure_real_spectralTest_le`, `altMeasure_real_spectralTest_eq_false_le`,
  `testRisk_spectralTest_le_of_bdd_diff_means`,
  `eventually_testRisk_spectralTest_le_of_bdd_diff_means`,
  `exists_tendsto_zero_spectral_bdd_diff_means`.
- **Spectral detection with known densities and separation subsets**:
  `measureReal_le_of_subset_density_lt`, `testRisk_densitySpectralTest_le`,
  `eventually_testRisk_densitySpectralTest_le_of_pos`, `exists_tendsto_zero_densitySpectralTest`,
  `testRisk_densitySpectralTest_le_of_known_densities`,
  `eventually_testRisk_densitySpectralTest_le`, `exists_tendsto_zero_spectral_known_densities`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 3.1 (Equation (3) and Theorem 3.6, `arxiv_draft_May28_2026.tex:254-275`):
  `indicatorWeights`, `densitySpectralTest`, `testRisk_densitySpectralTest_le_of_known_densities`,
  `eventually_testRisk_densitySpectralTest_le`, `exists_tendsto_zero_spectral_known_densities`.
- Section 3.2 (Theorem 3.8 and subset remark on `B ⊆ A`, `arxiv_draft_May28_2026.tex:287-291`):
  `spectralTest`, `spectralBddThreshold`, `testRisk_spectralTest_le_of_bdd_diff_means`,
  `eventually_testRisk_spectralTest_le_of_bdd_diff_means`,
  `exists_tendsto_zero_spectral_bdd_diff_means`, `measureReal_le_of_subset_density_lt`,
  `testRisk_densitySpectralTest_le`, `eventually_testRisk_densitySpectralTest_le_of_pos`,
  `exists_tendsto_zero_densitySpectralTest`.
- Section 4.5 and Section 4.7 (`arxiv_draft_May28_2026.tex:422-431,500-564`):
  finite-sample `ε`-net and Hoeffding proofs.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2506_21543

/-! ### Spectral Test and Indicator-Transformed Spectral Test -/

/-- Spectral threshold test rejecting the null hypothesis when the operator norm
`‖centeredOp n x μ‖` strictly exceeds `τ`. -/
@[expose] noncomputable def spectralTest (n : ℕ) (μ τ : ℝ) (x : Edge n → ℝ) : Bool := by
  classical
  exact decide (τ < ‖centeredOp n x μ‖)

/-- Unfolding identity for `spectralTest`. -/
theorem spectralTest_def (n : ℕ) (μ τ : ℝ) (x : Edge n → ℝ) :
    spectralTest n μ τ x = by
      classical exact decide (τ < ‖centeredOp n x μ‖) :=
  rfl

/-- Rejection criterion (`true`) for `spectralTest`. -/
@[simp]
theorem spectralTest_eq_true_iff (n : ℕ) (μ τ : ℝ) (x : Edge n → ℝ) :
    spectralTest n μ τ x = true ↔ τ < ‖centeredOp n x μ‖ := by
  classical
  rw [spectralTest_def, decide_eq_true_eq]

/-- Acceptance criterion (`false`) for `spectralTest`. -/
@[simp]
theorem spectralTest_eq_false_iff (n : ℕ) (μ τ : ℝ) (x : Edge n → ℝ) :
    spectralTest n μ τ x = false ↔ ‖centeredOp n x μ‖ ≤ τ := by
  classical
  rw [spectralTest_def, decide_eq_false_iff_not, not_lt]

/-- `spectralTest n μ τ` is measurable on `Edge n → ℝ`. -/
theorem measurable_spectralTest (n : ℕ) (μ τ : ℝ) : Measurable (spectralTest n μ τ) := by
  classical
  have hlt : MeasurableSet {x : Edge n → ℝ | τ < ‖centeredOp n x μ‖} :=
    measurableSet_lt measurable_const (measurable_opNorm_centeredOp n μ)
  have hfun : spectralTest n μ τ =
      fun x ↦ if τ < ‖centeredOp n x μ‖ then true else false := by
    funext x
    by_cases hx : τ < ‖centeredOp n x μ‖ <;> simp [spectralTest_def, hx]
  rw [hfun]
  exact Measurable.ite hlt measurable_const measurable_const

/-- Spectral decision threshold `4 (b - a) √((log 9) n + log (4 / δ))` for edge weights
supported in `[a, b]` at total risk level `δ`. -/
@[expose] noncomputable def spectralBddThreshold (a b δ : ℝ) (n : ℕ) : ℝ :=
  4 * (b - a) * √(Real.log 9 * n + Real.log (4 / δ))

/-- Unfolding identity for `spectralBddThreshold`. -/
theorem spectralBddThreshold_def (a b δ : ℝ) (n : ℕ) :
    spectralBddThreshold a b δ n = 4 * (b - a) * √(Real.log 9 * n + Real.log (4 / δ)) :=
  rfl

/-- Edge-wise `{0, 1}` indicator transformation `x e ↦ 1_{x e ∈ B}`. -/
@[expose] noncomputable def indicatorWeights {n : ℕ} (B : Set ℝ) (x : Edge n → ℝ)
    (e : Edge n) : ℝ := by
  classical
  exact if x e ∈ B then 1 else 0

/-- Unfolding identity for `indicatorWeights`. -/
theorem indicatorWeights_def {n : ℕ} (B : Set ℝ) (x : Edge n → ℝ) (e : Edge n) :
    indicatorWeights B x e = by
      classical exact if x e ∈ B then 1 else 0 :=
  rfl

/-- For any measurable set `B : Set ℝ`, `indicatorWeights B` is measurable on `Edge n → ℝ`. -/
theorem measurable_indicatorWeights (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (indicatorWeights (n := n) B) := by
  classical
  refine Measurable.of_eval fun e ↦ ?_
  have heq : (fun x : Edge n → ℝ ↦ indicatorWeights B x e) =
      fun x ↦ if x e ∈ B then (1 : ℝ) else 0 := by
    funext x
    rw [indicatorWeights_def]
  rw [heq]
  exact Measurable.ite ((measurable_pi_apply e) hB) measurable_const measurable_const

/-- Spectral test applied to indicator-transformed edge weights `indicatorWeights B x`, centered
at the null probability `P.real B`. -/
@[expose] noncomputable def densitySpectralTest (n : ℕ) (P : Measure ℝ) (B : Set ℝ) (τ : ℝ)
    (x : Edge n → ℝ) : Bool :=
  spectralTest n (P.real B) τ (indicatorWeights B x)

/-- Unfolding identity for `densitySpectralTest`. -/
theorem densitySpectralTest_def (n : ℕ) (P : Measure ℝ) (B : Set ℝ) (τ : ℝ) (x : Edge n → ℝ) :
    densitySpectralTest n P B τ x = spectralTest n (P.real B) τ (indicatorWeights B x) :=
  rfl

/-- Rejection criterion (`true`) for `densitySpectralTest`. -/
@[simp]
theorem densitySpectralTest_eq_true_iff (n : ℕ) (P : Measure ℝ) (B : Set ℝ) (τ : ℝ)
    (x : Edge n → ℝ) :
    densitySpectralTest n P B τ x = true ↔ τ < ‖centeredOp n (indicatorWeights B x) (P.real B)‖ :=
  spectralTest_eq_true_iff n (P.real B) τ (indicatorWeights B x)

/-- Acceptance criterion (`false`) for `densitySpectralTest`. -/
@[simp]
theorem densitySpectralTest_eq_false_iff (n : ℕ) (P : Measure ℝ) (B : Set ℝ) (τ : ℝ)
    (x : Edge n → ℝ) :
    densitySpectralTest n P B τ x = false ↔
      ‖centeredOp n (indicatorWeights B x) (P.real B)‖ ≤ τ :=
  spectralTest_eq_false_iff n (P.real B) τ (indicatorWeights B x)

/-- For any measurable set `B : Set ℝ`, `densitySpectralTest n P B τ` is measurable. -/
theorem measurable_densitySpectralTest (n : ℕ) (P : Measure ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (τ : ℝ) : Measurable (densitySpectralTest n P B τ) :=
  (measurable_spectralTest n (P.real B) τ).comp (measurable_indicatorWeights n hB)

/-! ### Private Helpers for Sub-Gaussian Tails, Net Bounds, and Edge Sums -/

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by
    have hc : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hle
    gcongr))

private lemma measureReal_union_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A B : Set Ω) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩)
    (measure_union_le A B)

private lemma measureReal_biUnion_finset_le {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (N : Finset α) (A : α → Set Ω) :
    μ.real (⋃ y ∈ N, A y) ≤ ∑ y ∈ N, μ.real (A y) := by
  rw [measureReal_def]
  have htop : (∑ y ∈ N, μ (A y)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _
  exact (ENNReal.toReal_mono htop (measure_biUnion_finset_le N A)).trans_eq
    (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _)

private lemma exists_mem_Icc_le_of_ae {P : Measure ℝ} [IsProbabilityMeasure P] {a b : ℝ}
    (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b) : a ≤ b := by
  obtain ⟨y, hy⟩ := hP.exists
  exact hy.1.trans hy.2

private lemma lt_of_ae_mem_Icc_of_integral_ne {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b : ℝ} (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b)
    (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc a b) (hμ : ∫ y, y ∂P ≠ ∫ y, y ∂Q) : a < b := by
  refine lt_of_le_of_ne (exists_mem_Icc_le_of_ae hP) ?_
  rintro rfl
  have haeP : (fun y : ℝ ↦ y) =ᵐ[P] fun _ ↦ a :=
    hP.mono fun y hy ↦ le_antisymm hy.2 hy.1
  have haeQ : (fun y : ℝ ↦ y) =ᵐ[Q] fun _ ↦ a :=
    hQ.mono fun y hy ↦ le_antisymm hy.2 hy.1
  have h1 : ∫ y, y ∂P = a := by
    rw [integral_congr_ae haeP, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 : ∫ y, y ∂Q = a := by
    rw [integral_congr_ae haeQ, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hμ (h1.trans h2.symm)

private lemma hasSubgaussianMGF_eval_sub {n : ℕ} {μ : Measure (Edge n → ℝ)}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {a b : ℝ}
    (e : Edge n) (hLaw : HasLaw (fun x : Edge n → ℝ ↦ x e) P μ)
    (hBdd : ∀ᵐ y ∂P, y ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun x : Edge n → ℝ ↦ x e - ∫ y, y ∂P) ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hb : ∀ᵐ x ∂μ, x e ∈ Set.Icc a b := by
    rw [← hLaw.map_eq] at hBdd
    exact (ae_map_iff hLaw.aemeasurable measurableSet_Icc).mp hBdd
  have hsg := hasSubgaussianMGF_of_mem_Icc hLaw.aemeasurable hb
  rwa [hLaw.integral_eq] at hsg

private lemma two_sided_hoeffding_edge_sum {n : ℕ} {μ : Measure (Edge n → ℝ)}
    [IsProbabilityMeasure μ]
    (h_indep : iIndepFun (fun e (x : Edge n → ℝ) ↦ x e) μ)
    (s : Finset (Edge n)) (w : Edge n → ℝ) (m : ℝ) {c₀ C : ℝ≥0}
    (hsubG : ∀ e ∈ s, HasSubgaussianMGF (fun x : Edge n → ℝ ↦ x e - m) c₀ μ)
    (hc_le : ∑ e ∈ s, w e ^ 2 * (c₀ : ℝ) ≤ (C : ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x : Edge n → ℝ | ε ≤ |∑ e ∈ s, w e * (x e - m)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (C : ℝ))) := by
  let Z : Edge n → (Edge n → ℝ) → ℝ := fun e x ↦ w e * (x e - m)
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun e r ↦ w e * (r - m)) (fun _ ↦ by fun_prop)
  have hnegZ_indep : iIndepFun (fun e x ↦ -(Z e x)) μ :=
    hZ_indep.comp (fun _ r ↦ -r) (fun _ ↦ measurable_neg)
  have hZ_subG : ∀ e ∈ s, HasSubgaussianMGF (Z e) (⟨w e ^ 2, sq_nonneg _⟩ * c₀) μ :=
    fun e he ↦ (hsubG e he).const_mul (w e)
  have hnegZ_subG :
      ∀ e ∈ s, HasSubgaussianMGF (fun x ↦ -(Z e x)) (⟨w e ^ 2, sq_nonneg _⟩ * c₀) μ :=
    fun e he ↦ (hZ_subG e he).neg
  have hc_nnreal : ∑ e ∈ s, ⟨w e ^ 2, sq_nonneg _⟩ * c₀ ≤ C := by
    rw [← NNReal.coe_le_coe]
    calc ((∑ e ∈ s, ⟨w e ^ 2, sq_nonneg _⟩ * c₀ : ℝ≥0) : ℝ)
        = ∑ e ∈ s, ((⟨w e ^ 2, sq_nonneg _⟩ * c₀ : ℝ≥0) : ℝ) := by simp only [NNReal.coe_sum]
      _ = ∑ e ∈ s, w e ^ 2 * (c₀ : ℝ) := Finset.sum_congr rfl fun _ _ ↦ rfl
      _ ≤ (C : ℝ) := hc_le
  have hsum_pos : HasSubgaussianMGF (fun x ↦ ∑ e ∈ s, Z e x) C μ :=
    hasSubgaussianMGF_mono (HasSubgaussianMGF.sum_of_iIndepFun hZ_indep hZ_subG) hc_nnreal
  have hsum_neg : HasSubgaussianMGF (fun x ↦ ∑ e ∈ s, -(Z e x)) C μ :=
    hasSubgaussianMGF_mono (HasSubgaussianMGF.sum_of_iIndepFun hnegZ_indep hnegZ_subG) hc_nnreal
  have hsub : {x : Edge n → ℝ | ε ≤ |∑ e ∈ s, Z e x|} ⊆
      {x : Edge n → ℝ | ε ≤ ∑ e ∈ s, Z e x} ∪
        {x : Edge n → ℝ | ε ≤ ∑ e ∈ s, -(Z e x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hx ⊢
    rcases le_abs'.mp hx with h | h
    · exact Or.inr (le_neg_of_le_neg h)
    · exact Or.inl h
  have h1 := hsum_pos.measure_ge_le hε
  have h2 := hsum_neg.measure_ge_le hε
  calc μ.real {x : Edge n → ℝ | ε ≤ |∑ e ∈ s, Z e x|}
      ≤ μ.real ({x : Edge n → ℝ | ε ≤ ∑ e ∈ s, Z e x} ∪
          {x : Edge n → ℝ | ε ≤ ∑ e ∈ s, -(Z e x)}) := measureReal_mono hsub
    _ ≤ μ.real {x : Edge n → ℝ | ε ≤ ∑ e ∈ s, Z e x} +
          μ.real {x : Edge n → ℝ | ε ≤ ∑ e ∈ s, -(Z e x)} := measureReal_union_le_add _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (C : ℝ))) + Real.exp (-ε ^ 2 / (2 * (C : ℝ))) := add_le_add h1 h2
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (C : ℝ))) := (two_mul _).symm

private lemma two_mul_sum_edge_sq_le_sq_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    2 * ∑ e : Edge n, y e.1.1 ^ 2 * y e.1.2 ^ 2 ≤ (∑ i : Fin n, y i ^ 2) ^ 2 := by
  let f : Edge n ⊕ Edge n → Fin n × Fin n :=
    Sum.elim (fun e ↦ e.1) (fun e ↦ (e.1.2, e.1.1))
  have hf_inj : Function.Injective f := by
    rintro (e₁ | e₁) (e₂ | e₂) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exfalso
      have h1 : e₁.1.1 = e₂.1.2 := congrArg Prod.fst he
      have h2 : e₁.1.2 = e₂.1.1 := congrArg Prod.snd he
      exact lt_asymm e₁.2 (h1 ▸ h2 ▸ e₂.2)
    · exfalso
      have h1 : e₁.1.2 = e₂.1.1 := congrArg Prod.fst he
      have h2 : e₁.1.1 = e₂.1.2 := congrArg Prod.snd he
      exact lt_asymm e₁.2 (h1 ▸ h2 ▸ e₂.2)
    · exact congrArg Sum.inr
        (Subtype.ext (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)))
  have hsum_eq : (∑ z : Edge n ⊕ Edge n, y (f z).1 ^ 2 * y (f z).2 ^ 2) =
      2 * ∑ e : Edge n, y e.1.1 ^ 2 * y e.1.2 ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr]
    have hswap : (∑ e : Edge n, y e.1.2 ^ 2 * y e.1.1 ^ 2) =
        ∑ e : Edge n, y e.1.1 ^ 2 * y e.1.2 ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
    rw [hswap, two_mul]
  have hmap : (∑ z : Edge n ⊕ Edge n, y (f z).1 ^ 2 * y (f z).2 ^ 2) =
      ∑ p ∈ Finset.univ.map ⟨f, hf_inj⟩, y p.1 ^ 2 * y p.2 ^ 2 :=
    (Finset.sum_map Finset.univ ⟨f, hf_inj⟩ (fun p : Fin n × Fin n ↦ y p.1 ^ 2 * y p.2 ^ 2)).symm
  have hle : ∑ p ∈ Finset.univ.map ⟨f, hf_inj⟩, y p.1 ^ 2 * y p.2 ^ 2 ≤
      ∑ p : Fin n × Fin n, y p.1 ^ 2 * y p.2 ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  have hprod : (∑ p : Fin n × Fin n, y p.1 ^ 2 * y p.2 ^ 2) = (∑ i : Fin n, y i ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  exact hsum_eq ▸ hmap ▸ hle.trans_eq hprod

private lemma two_mul_choose_two_cast (k : ℕ) (hk : 1 ≤ k) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hz : (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    zify [hk] at hnat
    exact hnat
  exact_mod_cast hz

private lemma inner_cliqueVec_lower_bound {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (hk2 : 2 ≤ k) (x : Edge n → ℝ) (μ_P μ_Q : ℝ) :
    ((k : ℝ) - 1) * (|μ_Q - μ_P| -
        (k.choose 2 : ℝ)⁻¹ * |∑ e ∈ cliqueEdges S, (x e - μ_Q)|) ≤
      ‖centeredOp n x μ_P‖ := by
  let xS : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if i ∈ S then (√(k : ℝ))⁻¹ else 0
  have hxS_apply : ∀ i : Fin n, xS i = if i ∈ S then (√(k : ℝ))⁻¹ else 0 := fun _ ↦ rfl
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hchoose_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hk2
  have hnorm_sq : ‖xS‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin n, (xS i) ^ 2 = if i ∈ S then (k : ℝ)⁻¹ else 0 := fun i ↦ by
      rw [hxS_apply i]
      split_ifs
      · rw [inv_pow, Real.sq_sqrt hk_pos.le]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hnorm : ‖xS‖ = 1 := by
    nlinarith [norm_nonneg xS]
  have hcs : |⟪xS, centeredOp n x μ_P xS⟫_ℝ| ≤ ‖centeredOp n x μ_P‖ := by
    have h1 := abs_real_inner_le_norm xS (centeredOp n x μ_P xS)
    have h2 := (centeredOp n x μ_P).le_opNorm xS
    rw [hnorm, one_mul] at h1
    rw [hnorm, mul_one] at h2
    exact h1.trans h2
  have hinner_eq : ⟪xS, centeredOp n x μ_P xS⟫_ℝ =
      (2 / (k : ℝ)) * ∑ e ∈ cliqueEdges S, (x e - μ_P) := by
    rw [inner_centeredOp_eq]
    have hterm : ∀ e : Edge n,
        (x e - μ_P) * xS e.1.1 * xS e.1.2 =
          if e ∈ cliqueEdges S then (k : ℝ)⁻¹ * (x e - μ_P) else 0 := fun e ↦ by
      by_cases he : e ∈ cliqueEdges S
      · rw [ite_eq_left he]
        rw [mem_cliqueEdges] at he
        rw [hxS_apply e.1.1, hxS_apply e.1.2, ite_eq_left he.1, ite_eq_left he.2]
        have hsq : (√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹ = (k : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hk_pos.le]
        calc (x e - μ_P) * (√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹
            = (x e - μ_P) * ((√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹) := by ring
          _ = (k : ℝ)⁻¹ * (x e - μ_P) := by rw [hsq, mul_comm]
      · rw [ite_eq_right he, hxS_apply e.1.1, hxS_apply e.1.2]
        have hnot : ¬ (e.1.1 ∈ S ∧ e.1.2 ∈ S) := by rwa [← mem_cliqueEdges]
        by_cases h1 : e.1.1 ∈ S
        · have h2 : e.1.2 ∉ S := fun h2 ↦ hnot ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    ring
  have hsplit : (∑ e ∈ cliqueEdges S, (x e - μ_P)) =
      (k.choose 2 : ℝ) * (μ_Q - μ_P) + ∑ e ∈ cliqueEdges S, (x e - μ_Q) := by
    have hcongr : (∑ e ∈ cliqueEdges S, (x e - μ_P)) =
        ∑ e ∈ cliqueEdges S, ((μ_Q - μ_P) + (x e - μ_Q)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, card_cliqueEdges, hS, nsmul_eq_mul]
  have hcoef1 : (2 / (k : ℝ)) * (k.choose 2 : ℝ) = (k : ℝ) - 1 := by
    have hmul := two_mul_choose_two_cast k (by omega)
    field_simp [hk_pos.ne']
    linarith
  have hcoef2 : (2 / (k : ℝ)) = ((k : ℝ) - 1) * (k.choose 2 : ℝ)⁻¹ := by
    have hmul := two_mul_choose_two_cast k (by omega)
    field_simp [hk_pos.ne', hchoose_pos.ne']
    linarith
  have hfactor : ⟪xS, centeredOp n x μ_P xS⟫_ℝ =
      ((k : ℝ) - 1) * ((μ_Q - μ_P) +
        (k.choose 2 : ℝ)⁻¹ * ∑ e ∈ cliqueEdges S, (x e - μ_Q)) := by
    rw [hinner_eq, hsplit, mul_add, ← mul_assoc, hcoef1, hcoef2, mul_assoc, ← mul_add]
  have habs : ((k : ℝ) - 1) * (|μ_Q - μ_P| -
      (k.choose 2 : ℝ)⁻¹ * |∑ e ∈ cliqueEdges S, (x e - μ_Q)|) ≤
      |⟪xS, centeredOp n x μ_P xS⟫_ℝ| := by
    rw [hfactor, abs_mul, abs_of_nonneg hk1]
    refine mul_le_mul_of_nonneg_left ?_ hk1
    have hrev := abs_sub_abs_le_abs_add (μ_Q - μ_P)
      ((k.choose 2 : ℝ)⁻¹ * ∑ e ∈ cliqueEdges S, (x e - μ_Q))
    rwa [abs_mul, abs_of_nonneg (inv_nonneg.mpr hchoose_pos.le)] at hrev
  exact habs.trans hcs

/-! ### Spectral Detection Under Bounded Support and Distinct Means -/

/-- Null tail bound for `spectralTest`: under `nullMeasure n P` with `P` supported in `[a, b]` and
`0 < δ < 1`, the Type I error probability is at most `δ / 2`. -/
theorem nullMeasure_real_spectralTest_le (n : ℕ) {a b δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b) :
    (nullMeasure n P).real
        {x | spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n) x = true} ≤
      δ / 2 := by
  have hab : a ≤ b := exists_mem_Icc_le_of_ae hP
  let μ_P : ℝ := ∫ y, y ∂P
  let τ : ℝ := spectralBddThreshold a b δ n
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hae_P : ∀ᵐ y ∂P, y = a := hP.mono fun y hy ↦ le_antisymm hy.2 hy.1
    have hμ_eq : μ_P = a := by
      dsimp [μ_P]
      rw [integral_congr_ae hae_P, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hae_coord : ∀ e : Edge n, ∀ᵐ x ∂(nullMeasure n P), x e = a := fun e ↦ by
      have hLaw := hasLaw_eval_nullMeasure n P e
      rw [← hLaw.map_eq] at hae_P
      exact (ae_map_iff hLaw.aemeasurable (measurableSet_singleton a)).mp hae_P
    have hae_all : ∀ᵐ x ∂(nullMeasure n P), ∀ e : Edge n, x e = a := ae_all_iff.mpr hae_coord
    have hae_false : ∀ᵐ x ∂(nullMeasure n P),
        spectralTest n μ_P τ x = false := by
      filter_upwards [hae_all] with x hx
      rw [spectralTest_eq_false_iff]
      have hzero : centeredOp n x μ_P = 0 := by
        ext y i
        have hinner0 : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, centeredOp n x μ_P z⟫_ℝ = 0 :=
          fun z ↦ by simp [inner_centeredOp_eq, hx, hμ_eq]
        have hsym := isSymmetric_centeredOp n x μ_P
        have h0 := hsym.inner_map_self_eq_zero.mp fun z ↦ by
          rw [hsym z z]
          exact hinner0 z
        exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ T y i) h0
      rw [hzero, norm_zero]
      dsimp [τ]
      rw [spectralBddThreshold_def]
      positivity
    have hzero_set :
        (nullMeasure n P) {x | spectralTest n μ_P τ x = true} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_false)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      intro hf
      rw [hx] at hf
      exact absurd hf (by decide)
    rw [measureReal_def, hzero_set, ENNReal.toReal_zero]
    positivity
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
    have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have harg : 0 < Real.log 9 * n + Real.log (4 / δ) := by positivity
    have hτ_nn : 0 ≤ τ := by
      dsimp [τ]
      rw [spectralBddThreshold_def]
      positivity
    obtain ⟨N, hN_sphere, hN_cover, hN_card⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin n))
        (η := (4⁻¹ : ℝ≥0)) (by norm_num)
    have hcover_bound :
        {x : Edge n → ℝ | τ < ‖centeredOp n x μ_P‖} ⊆
          ⋃ y ∈ N, {x : Edge n → ℝ | τ / 2 ≤ |⟪y, centeredOp n x μ_P y⟫_ℝ|} := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and,
        not_le] at hnot
      have hnorm_le :=
        ContinuousLinearMap.norm_le_of_isSymmetric_of_abs_re_inner_map_self_le_of_isCover
          (centeredOp n x μ_P) (isSymmetric_centeredOp n x μ_P)
          (η := (4⁻¹ : ℝ≥0)) (by norm_num) (M := τ / 2) (by linarith)
          (hN_sphere.trans Metric.sphere_subset_closedBall)
          (fun y hy ↦ by
            simpa only [RCLike.re_to_real, real_inner_comm (centeredOp n x μ_P y) y] using
              (hnot y hy).le)
          hN_cover
      have hcoef : (1 - 2 * ((4⁻¹ : ℝ≥0) : ℝ))⁻¹ * (τ / 2) = τ := by norm_num; ring
      rw [hcoef] at hnorm_le
      exact not_le_of_gt hx hnorm_le
    let C : ℝ≥0 := ⟨(b - a) ^ 2 / 2, by positivity⟩
    have hpoint : ∀ y ∈ N,
        (nullMeasure n P).real {x : Edge n → ℝ | τ / 2 ≤ |⟪y, centeredOp n x μ_P y⟫_ℝ|} ≤
          2 * Real.exp (-(Real.log 9 * n + Real.log (4 / δ))) := by
      intro y hy
      have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sphere hy)
      have hy_sq : ∑ i : Fin n, y i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hy_norm, one_pow]
      let w : Edge n → ℝ := fun e ↦ y e.1.1 * y e.1.2
      have hset_eq :
          {x : Edge n → ℝ | τ / 2 ≤ |⟪y, centeredOp n x μ_P y⟫_ℝ|} =
            {x : Edge n → ℝ | τ / 4 ≤ |∑ e : Edge n, w e * (x e - μ_P)|} := by
        ext x
        simp only [Set.mem_ofPred_eq, inner_centeredOp_eq, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsum_eq : (∑ e : Edge n, (x e - μ_P) * y e.1.1 * y e.1.2) =
            ∑ e : Edge n, w e * (x e - μ_P) :=
          Finset.sum_congr rfl fun e _ ↦ by dsimp [w]; ring
        rw [hsum_eq]
        constructor <;> intro h <;> linarith
      have hc₀ : ∀ e ∈ (Finset.univ : Finset (Edge n)),
          HasSubgaussianMGF (fun x : Edge n → ℝ ↦ x e - μ_P) ((‖b - a‖₊ / 2) ^ 2)
            (nullMeasure n P) :=
        fun e _ ↦ hasSubgaussianMGF_eval_sub e (hasLaw_eval_nullMeasure n P e) hP
      have hcsum_le : ∑ e : Edge n, w e ^ 2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ (C : ℝ) := by
        have hnn : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ((b - a) / 2) ^ 2 := by
          rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
            abs_of_nonneg hba.le]
          rfl
        rw [hnn, ← Finset.sum_mul]
        have h2 : 2 * ∑ e : Edge n, w e ^ 2 ≤ 1 := by
          have h2' := two_mul_sum_edge_sq_le_sq_sum y
          rw [hy_sq, one_pow] at h2'
          refine h2'.trans_eq' (congrArg (2 * ·) (Finset.sum_congr rfl fun e _ ↦ ?_))
          dsimp [w]; ring
        have hhalf : ∑ e : Edge n, w e ^ 2 ≤ 1 / 2 := by linarith
        change (∑ e : Edge n, w e ^ 2) * ((b - a) / 2) ^ 2 ≤ (b - a) ^ 2 / 2
        calc (∑ e : Edge n, w e ^ 2) * ((b - a) / 2) ^ 2
            ≤ (1 / 2 : ℝ) * ((b - a) / 2) ^ 2 := mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
          _ = (b - a) ^ 2 / 8 := by ring
          _ ≤ (b - a) ^ 2 / 2 := by linarith [sq_nonneg (b - a)]
      have hhoeff := two_sided_hoeffding_edge_sum (iIndepFun_eval_nullMeasure n P) Finset.univ w
        μ_P hc₀ hcsum_le (by linarith : 0 ≤ τ / 4)
      have hexp_eq : -(τ / 4) ^ 2 / (2 * (C : ℝ)) = -(Real.log 9 * n + Real.log (4 / δ)) := by
        have hC_val : 2 * (C : ℝ) = (b - a) ^ 2 := by
          change 2 * ((b - a) ^ 2 / 2) = (b - a) ^ 2; ring
        have hτ4 : (τ / 4) ^ 2 = (b - a) ^ 2 * (Real.log 9 * n + Real.log (4 / δ)) := by
          dsimp [τ]
          rw [spectralBddThreshold_def,
            show 4 * (b - a) * √(Real.log 9 * n + Real.log (4 / δ)) / 4 =
              (b - a) * √(Real.log 9 * n + Real.log (4 / δ)) by ring,
            mul_pow, Real.sq_sqrt harg.le]
        rw [hC_val, hτ4, neg_div]
        field_simp [hba.ne']
      rw [hset_eq]
      exact hhoeff.trans_eq (by rw [hexp_eq])
    have hset_true :
        {x : Edge n → ℝ | spectralTest n μ_P τ x = true} =
          {x : Edge n → ℝ | τ < ‖centeredOp n x μ_P‖} := by
      ext x; simp
    have hcard_9 : (N.card : ℝ) ≤ (9 : ℝ) ^ n := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      rw [hfin] at hN_card
      have h9 : (1 + 2 / ((4⁻¹ : ℝ≥0) : ℝ)) = 9 := by norm_num
      rwa [h9] at hN_card
    have hexp_val :
        2 * Real.exp (-(Real.log 9 * n + Real.log (4 / δ))) =
          ((9 : ℝ) ^ n)⁻¹ * (δ / 2) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, mul_comm (Real.log 9) n,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9),
        Real.exp_log (div_pos (by norm_num) hδ₀)]
      field_simp [hδ₀.ne']
      norm_num
    calc (nullMeasure n P).real {x | spectralTest n μ_P τ x = true}
        ≤ (nullMeasure n P).real (⋃ y ∈ N, {x | τ / 2 ≤ |⟪y, centeredOp n x μ_P y⟫_ℝ|}) :=
          measureReal_mono (hset_true ▸ hcover_bound) (measure_ne_top _ _)
      _ ≤ ∑ y ∈ N, (nullMeasure n P).real {x | τ / 2 ≤ |⟪y, centeredOp n x μ_P y⟫_ℝ|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _y ∈ N, (2 * Real.exp (-(Real.log 9 * n + Real.log (4 / δ)))) :=
          Finset.sum_le_sum hpoint
      _ = (N.card : ℝ) * (2 * Real.exp (-(Real.log 9 * n + Real.log (4 / δ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 : ℝ) ^ n * (2 * Real.exp (-(Real.log 9 * n + Real.log (4 / δ)))) :=
          mul_le_mul_of_nonneg_right hcard_9 (by positivity)
      _ = δ / 2 := by
          rw [hexp_val, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Alternative tail bound for `spectralTest`: under `altMeasure n k P Q` with `Q` supported in
`[a, b]`, `0 < δ < 1`, `2 ≤ k ≤ n`, and the mean-separation condition, the Type II error
probability is at most `δ / 2`. -/
theorem altMeasure_real_spectralTest_eq_false_le (n k : ℕ) {a b δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc a b) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hgap : spectralBddThreshold a b δ n <
      ((k : ℝ) - 1) * (|∫ y, y ∂Q - ∫ y, y ∂P| -
        (b - a) * √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ)))) :
    (altMeasure n k P Q).real
        {x | spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n) x = false} ≤
      δ / 2 := by
  have hab : a ≤ b := exists_mem_Icc_le_of_ae hQ
  let μ_P : ℝ := ∫ y, y ∂P
  let μ_Q : ℝ := ∫ y, y ∂Q
  let τ : ℝ := spectralBddThreshold a b δ n
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hchoose_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hS_bound : ∀ S ∈ cliqueSubsets n k,
      (plantedMeasureGiven P Q S).real {x | spectralTest n μ_P τ x = false} ≤ δ / 2 := by
    intro S hS
    have hScard : S.card = k := mem_cliqueSubsets.mp hS
    rcases hab.eq_or_lt with rfl | hab_lt
    · have hae_Q : ∀ᵐ y ∂Q, y = a := hQ.mono fun y hy ↦ le_antisymm hy.2 hy.1
      have hμQ_eq : μ_Q = a := by
        dsimp [μ_Q]
        rw [integral_congr_ae hae_Q, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hae_coord : ∀ e ∈ cliqueEdges S, ∀ᵐ x ∂(plantedMeasureGiven P Q S), x e = a :=
        fun e he ↦ by
          have hLaw := hasLaw_eval_plantedMeasureGiven_of_mem P Q he
          rw [← hLaw.map_eq] at hae_Q
          exact (ae_map_iff hLaw.aemeasurable (measurableSet_singleton a)).mp hae_Q
      have hae_all : ∀ᵐ x ∂(plantedMeasureGiven P Q S), ∀ e ∈ cliqueEdges S, x e = a :=
        (ae_ball_iff (cliqueEdges S).countable_toSet).mpr hae_coord
      have hτ0 : τ = 0 := by
        dsimp [τ]
        rw [spectralBddThreshold_def]
        ring
      have hpos_gap : 0 < ((k : ℝ) - 1) * |μ_Q - μ_P| := by
        have hgap' := hgap
        rw [spectralBddThreshold_def] at hgap'
        simpa [μ_P, μ_Q] using hgap'
      have hae_true : ∀ᵐ x ∂(plantedMeasureGiven P Q S), spectralTest n μ_P τ x = true := by
        filter_upwards [hae_all] with x hx
        rw [spectralTest_eq_true_iff, hτ0]
        have hsum0 : ∑ e ∈ cliqueEdges S, (x e - μ_Q) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by rw [hx e he, hμQ_eq, sub_self]
        have hlow := inner_cliqueVec_lower_bound hScard hk2 x μ_P μ_Q
        rw [hsum0, abs_zero, mul_zero, sub_zero] at hlow
        exact hpos_gap.trans_le hlow
      have hzero_set :
          (plantedMeasureGiven P Q S) {x | spectralTest n μ_P τ x = false} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_true)
        simp only [Set.mem_ofPred_eq] at hx ⊢
        intro ht
        rw [hx] at ht
        exact absurd ht (by decide)
      rw [measureReal_def, hzero_set, ENNReal.toReal_zero]
      positivity
    · have hba : 0 < b - a := sub_pos.mpr hab_lt
      let dev : ℝ := (b - a) * √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))
      let ε : ℝ := (k.choose 2 : ℝ) * dev
      have hε_nn : 0 ≤ ε := by dsimp [ε, dev]; positivity
      have hsub :
          {x : Edge n → ℝ | spectralTest n μ_P τ x = false} ⊆
            {x : Edge n → ℝ | ε ≤ |∑ e ∈ cliqueEdges S, (x e - μ_Q)|} := by
        intro x hx
        rw [Set.mem_ofPred_eq, spectralTest_eq_false_iff] at hx
        have hlow := inner_cliqueVec_lower_bound hScard hk2 x μ_P μ_Q
        have hlt_dev : ((k : ℝ) - 1) * (|μ_Q - μ_P| -
            (k.choose 2 : ℝ)⁻¹ * |∑ e ∈ cliqueEdges S, (x e - μ_Q)|) <
            ((k : ℝ) - 1) * (|μ_Q - μ_P| - dev) :=
          (hlow.trans hx).trans_lt hgap
        have hlt_inv : dev < (k.choose 2 : ℝ)⁻¹ * |∑ e ∈ cliqueEdges S, (x e - μ_Q)| := by
          have hlt' := lt_of_mul_lt_mul_left hlt_dev hk1_pos.le
          linarith
        have hle_mul : (k.choose 2 : ℝ) * dev ≤ |∑ e ∈ cliqueEdges S, (x e - μ_Q)| := by
          calc (k.choose 2 : ℝ) * dev
              ≤ (k.choose 2 : ℝ) * ((k.choose 2 : ℝ)⁻¹ * |∑ e ∈ cliqueEdges S, (x e - μ_Q)|) :=
                mul_le_mul_of_nonneg_left hlt_inv.le hchoose_pos.le
            _ = |∑ e ∈ cliqueEdges S, (x e - μ_Q)| := by
                rw [← mul_assoc, mul_inv_cancel₀ hchoose_pos.ne', one_mul]
        exact hle_mul
      let C : ℝ≥0 := ⟨(k.choose 2 : ℝ) * (b - a) ^ 2, by positivity⟩
      have hc₀ : ∀ e ∈ cliqueEdges S,
          HasSubgaussianMGF (fun x : Edge n → ℝ ↦ x e - μ_Q) ((‖b - a‖₊ / 2) ^ 2)
            (plantedMeasureGiven P Q S) :=
        fun e he ↦ hasSubgaussianMGF_eval_sub e (hasLaw_eval_plantedMeasureGiven_of_mem P Q he) hQ
      have hcsum_le :
          ∑ _e ∈ cliqueEdges S, (1 : ℝ) ^ 2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ (C : ℝ) := by
        have hnn : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ((b - a) / 2) ^ 2 := by
          rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
            abs_of_nonneg hba.le]
          rfl
        change ∑ _e ∈ cliqueEdges S, (1 : ℝ) ^ 2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤
          (k.choose 2 : ℝ) * (b - a) ^ 2
        rw [hnn, Finset.sum_const, card_cliqueEdges, hScard, nsmul_eq_mul, one_pow, one_mul]
        nlinarith [sq_nonneg (b - a), hchoose_pos]
      have hhoeff := two_sided_hoeffding_edge_sum (iIndepFun_eval_plantedMeasureGiven P Q S)
        (cliqueEdges S) (fun _ ↦ 1) μ_Q hc₀ hcsum_le hε_nn
      have hexp_eq : -ε ^ 2 / (2 * (C : ℝ)) = -Real.log (4 / δ) := by
        have hC_val : 2 * (C : ℝ) = 2 * (k.choose 2 : ℝ) * (b - a) ^ 2 := by
          change 2 * ((k.choose 2 : ℝ) * (b - a) ^ 2) = _; ring
        have hε_sq : ε ^ 2 = 2 * (k.choose 2 : ℝ) * (b - a) ^ 2 * Real.log (4 / δ) := by
          dsimp [ε, dev]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hchoose_pos.ne']
        rw [hC_val, hε_sq, neg_div]
        field_simp [hchoose_pos.ne', hba.ne']
      calc (plantedMeasureGiven P Q S).real {x | spectralTest n μ_P τ x = false}
          ≤ (plantedMeasureGiven P Q S).real {x | ε ≤ |∑ e ∈ cliqueEdges S, (x e - μ_Q)|} :=
            measureReal_mono hsub
        _ = (plantedMeasureGiven P Q S).real
              {x | ε ≤ |∑ e ∈ cliqueEdges S, (1 : ℝ) * (x e - μ_Q)|} := by
            simp only [one_mul]
        _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (C : ℝ))) := hhoeff
        _ = 2 * Real.exp (-Real.log (4 / δ)) := by rw [hexp_eq]
        _ = δ / 2 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ₀)]
            field_simp [hδ₀.ne']
            norm_num
  rw [altMeasure_real_apply]
  have hchoose_nk_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  calc (n.choose k : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n k,
        (plantedMeasureGiven P Q S).real {x | spectralTest n μ_P τ x = false}
      ≤ (n.choose k : ℝ)⁻¹ * ∑ _S ∈ cliqueSubsets n k, (δ / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_bound) (inv_nonneg.mpr hchoose_nk_pos.le)
    _ = (n.choose k : ℝ)⁻¹ * ((n.choose k : ℝ) * (δ / 2)) := by
        rw [Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul]
    _ = δ / 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hchoose_nk_pos.ne', one_mul]

/-- Non-asymptotic finite-`n` risk bound for `spectralTest` under bounded support and mean
separation. -/
theorem testRisk_spectralTest_le_of_bdd_diff_means (n k : ℕ) {a b δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b) (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc a b) (hk2 : 2 ≤ k)
    (hgap : spectralBddThreshold a b δ n <
      ((k : ℝ) - 1) * (|∫ y, y ∂Q - ∫ y, y ∂P| -
        (b - a) * √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ)))) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n)) ≤
      δ := by
  rw [testRisk_def]
  have h1 := nullMeasure_real_spectralTest_le n hδ₀ hδ₁ hP
  have h2 : (altMeasure n k P Q).real
      {x | spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n) x = false} ≤ δ / 2 := by
    by_cases hkn : k ≤ n
    · exact altMeasure_real_spectralTest_eq_false_le n k hδ₀ hδ₁ hQ hk2 hkn hgap
    · have halt0 : altMeasure n k P Q = 0 := by
        have hcard : (cliqueSubsets n k).card = 0 := by
          rw [card_cliqueSubsets, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
        rw [altMeasure_def, Finset.card_eq_zero.mp hcard]
        simp
      rw [halt0, measureReal_zero_apply]
      positivity
  linarith

/-- `(1 + o(1))` asymptotic spectral detection theorem for bounded-support distributions with
distinct means: there exists `o : ℕ → ℝ` with `o n → 0` such that any clique-size sequence `k`
eventually exceeding `(1 + o n) * spectralBddThreshold a b δ n / |μ_Q - μ_P|` achieves risk at
most `δ` eventually. -/
theorem exists_tendsto_zero_spectral_bdd_diff_means {a b δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b) (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc a b)
    (hμ : ∫ y, y ∂P ≠ ∫ y, y ∂Q) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ k : ℕ → ℕ,
        (∀ᶠ (n : ℕ) in atTop,
          (1 + o n) * (spectralBddThreshold a b δ n / |∫ y, y ∂Q - ∫ y, y ∂P|) < k n) →
        ∀ᶠ (n : ℕ) in atTop,
          testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
            (spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n)) ≤ δ := by
  have hab : a < b := lt_of_ae_mem_Icc_of_integral_ne hP hQ hμ
  have hba : 0 < b - a := sub_pos.mpr hab
  have hΔ_pos : 0 < |∫ y, y ∂Q - ∫ y, y ∂P| := abs_pos.mpr (sub_ne_zero.mpr hμ.symm)
  let Δ : ℝ := |∫ y, y ∂Q - ∫ y, y ∂P|
  let τ : ℕ → ℝ := fun n ↦ spectralBddThreshold a b δ n
  let M : ℕ → ℝ := fun n ↦ τ n / Δ
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have harg_tend : Tendsto (fun n : ℕ ↦ Real.log 9 * n + Real.log (4 / δ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hlog9).atTop_add tendsto_const_nhds
  have hsqrt_tend :
      Tendsto (fun n : ℕ ↦ √(Real.log 9 * n + Real.log (4 / δ))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp harg_tend ((max B 0) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    exact (le_max_left B 0).trans
      ((Real.sqrt_sq (le_max_right B 0)).symm.trans_le (Real.sqrt_le_sqrt (hN n hn)))
  have hM_tend : Tendsto M atTop atTop := by
    dsimp [M, τ]
    simp_rw [spectralBddThreshold_def]
    exact ((hsqrt_tend.const_mul_atTop (by positivity : 0 < 4 * (b - a))).atTop_div_const hΔ_pos)
  let errLower : ℕ → ℝ := fun n ↦
    (b - a) * √(2 / (M n * (M n - 1) / 2) * Real.log (4 / δ))
  let c : ℕ → ℝ := fun n ↦ (1 - 1 / M n) * (1 - errLower n / Δ)
  have herr_tend : Tendsto errLower atTop (nhds 0) := by
    have hprod : Tendsto (fun n ↦ M n * (M n - 1) / 2) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM_tend (max 3 (2 * B))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hMn : max 3 (2 * B) ≤ M n := hN n hn
      have h3 : 3 ≤ M n := (le_max_left 3 (2 * B)).trans hMn
      have hB : 2 * B ≤ M n := (le_max_right 3 (2 * B)).trans hMn
      have h1 : 2 ≤ M n - 1 := by linarith
      nlinarith
    have hdiv : Tendsto (fun n ↦ 2 / (M n * (M n - 1) / 2) * Real.log (4 / δ)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hprod).mul
        (tendsto_const_nhds (x := Real.log (4 / δ)))
    have hsqrt0 : Tendsto (fun n ↦ √(2 / (M n * (M n - 1) / 2) * Real.log (4 / δ)))
        atTop (nhds 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hdiv
      simpa [Function.comp_def, Real.sqrt_zero] using hc
    have herr0 : Tendsto (fun n ↦ (b - a) * √(2 / (M n * (M n - 1) / 2) * Real.log (4 / δ)))
        atTop (nhds ((b - a) * 0)) := tendsto_const_nhds.mul hsqrt0
    simpa [errLower] using herr0
  have hc_tend : Tendsto c atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦ 1 - 1 / M n) atTop (nhds 1) := by
      have hdiv0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM_tend
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
    have h2 : Tendsto (fun n ↦ 1 - errLower n / Δ) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (herr_tend.div_const Δ)
    simpa [c] using h1.mul h2
  let o : ℕ → ℝ := fun n ↦ if 1 / 2 ≤ c n then max 0 ((c n)⁻¹ - 1) else 0
  have ho_tend : Tendsto o atTop (nhds 0) := by
    have hmax : Tendsto (fun n ↦ max 0 ((c n)⁻¹ - 1)) atTop (nhds 0) := by
      have hinv := (hc_tend.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hinv
    have hev : o =ᶠ[atTop] fun n ↦ max 0 ((c n)⁻¹ - 1) := by
      filter_upwards [hc_tend.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with n hn
      dsimp [o]
      rw [ite_eq_left hn]
    exact hmax.congr' hev.symm
  refine ⟨o, ho_tend, fun k hk ↦ ?_⟩
  have hM2 : ∀ᶠ n in atTop, 2 ≤ M n := hM_tend.eventually_ge_atTop 2
  have herr_lt : ∀ᶠ n in atTop, errLower n < Δ := herr_tend.eventually (eventually_lt_nhds hΔ_pos)
  have hc_ge : ∀ᶠ n in atTop, 1 / 2 ≤ c n :=
    hc_tend.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hk, hM2, herr_lt, hc_ge] with n hkn_lt hM_ge2 herr_lt_Δ hc_ge_half
  have ho_nn : 0 ≤ o n := by
    by_cases hc : 1 / 2 ≤ c n
    · dsimp [o]
      rw [ite_eq_left hc]
      exact le_max_left _ _
    · dsimp [o]
      rw [ite_eq_right hc]
  have hc_pos : 0 < c n := by linarith
  have h1o_ge : (c n)⁻¹ ≤ 1 + o n := by
    dsimp [o]
    rw [ite_eq_left hc_ge_half]
    linarith [le_max_right (0 : ℝ) ((c n)⁻¹ - 1)]
  have h1oc : 1 ≤ (1 + o n) * c n := by
    conv_lhs => rw [← inv_mul_cancel₀ hc_pos.ne']
    exact mul_le_mul_of_nonneg_right h1o_ge hc_pos.le
  have hM_pos : 0 < M n := by linarith
  have hk_gt_M : M n < (k n : ℝ) := by
    have h1 : M n ≤ (1 + o n) * M n := le_mul_of_one_le_left hM_pos.le (by linarith)
    exact h1.trans_lt hkn_lt
  have hk2 : 2 ≤ k n := by
    have h2 : (2 : ℝ) < (k n : ℝ) := hM_ge2.trans_lt hk_gt_M
    exact_mod_cast h2.le
  have hchoose_eq : ((k n).choose 2 : ℝ) = (k n : ℝ) * ((k n : ℝ) - 1) / 2 := by
    have h := two_mul_choose_two_cast (k n) (by omega)
    linarith
  have hchoose_ge : M n * (M n - 1) / 2 ≤ ((k n).choose 2 : ℝ) := by
    rw [hchoose_eq]
    have hmul : M n * (M n - 1) ≤ (k n : ℝ) * ((k n : ℝ) - 1) := by
      gcongr
      linarith
    linarith
  have hMprod_pos : 0 < M n * (M n - 1) / 2 := by
    have : 0 < M n - 1 := by linarith
    positivity
  have hchoose_pos : 0 < ((k n).choose 2 : ℝ) := hMprod_pos.trans_le hchoose_ge
  have herr_le : (b - a) * √(2 / ((k n).choose 2 : ℝ) * Real.log (4 / δ)) ≤ errLower n := by
    dsimp [errLower]
    gcongr
  have h1_sub_M : 0 < 1 - 1 / M n := by
    rw [sub_pos, div_lt_one hM_pos]; linarith
  have h1_sub_k : 1 - 1 / M n ≤ 1 - 1 / (k n : ℝ) := by
    gcongr
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by linarith
  have hk_sub_ge : (k n : ℝ) * (1 - 1 / M n) ≤ (k n : ℝ) - 1 := by
    calc (k n : ℝ) * (1 - 1 / M n)
        ≤ (k n : ℝ) * (1 - 1 / (k n : ℝ)) := mul_le_mul_of_nonneg_left h1_sub_k hk_pos.le
      _ = (k n : ℝ) - 1 := by field_simp [hk_pos.ne']
  have hΔ_sub_ge : Δ - errLower n ≤
      Δ - (b - a) * √(2 / ((k n).choose 2 : ℝ) * Real.log (4 / δ)) := by
    linarith
  have hgap : τ n < ((k n : ℝ) - 1) *
      (Δ - (b - a) * √(2 / ((k n).choose 2 : ℝ) * Real.log (4 / δ))) := by
    have hτ_eq : τ n = M n * Δ := by dsimp [M]; rw [div_mul_cancel₀ _ hΔ_pos.ne']
    have hΔc_pos : 0 < Δ * c n := mul_pos hΔ_pos hc_pos
    have hΔc_eq : Δ * c n = (1 - 1 / M n) * (Δ - errLower n) := by
      dsimp [c]
      rw [← mul_assoc, mul_comm Δ (1 - 1 / M n), mul_assoc, mul_sub, mul_one,
        mul_div_cancel₀ _ hΔ_pos.ne']
    calc τ n = M n * Δ := hτ_eq
      _ ≤ (1 + o n) * c n * (M n * Δ) := le_mul_of_one_le_left (by positivity) h1oc
      _ = ((1 + o n) * M n) * (Δ * c n) := by ring
      _ < (k n : ℝ) * (Δ * c n) := mul_lt_mul_of_pos_right hkn_lt hΔc_pos
      _ = ((k n : ℝ) * (1 - 1 / M n)) * (Δ - errLower n) := by rw [hΔc_eq, mul_assoc]
      _ ≤ ((k n : ℝ) - 1) * (Δ - (b - a) * √(2 / ((k n).choose 2 : ℝ) * Real.log (4 / δ))) := by
          exact mul_le_mul hk_sub_ge hΔ_sub_ge (by linarith) (by linarith)
  exact testRisk_spectralTest_le_of_bdd_diff_means n (k n) hδ₀ hδ₁ hP hQ hk2 hgap

/-- Fixed-`ε` asymptotic spectral detection theorem for bounded-support distributions with
distinct means. -/
theorem eventually_testRisk_spectralTest_le_of_bdd_diff_means {a b δ ε : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ y ∂P, y ∈ Set.Icc a b) (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc a b)
    (hμ : ∫ y, y ∂P ≠ ∫ y, y ∂Q) {k : ℕ → ℕ}
    (hk : ∀ᶠ (n : ℕ) in atTop,
      (1 + ε) * (spectralBddThreshold a b δ n / |∫ y, y ∂Q - ∫ y, y ∂P|) < k n) :
    ∀ᶠ (n : ℕ) in atTop,
      testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n)) ≤ δ := by
  obtain ⟨o, ho_tend, ho_spec⟩ :=
    exists_tendsto_zero_spectral_bdd_diff_means hδ₀ hδ₁ hP hQ hμ
  have hab : a < b := lt_of_ae_mem_Icc_of_integral_ne hP hQ hμ
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hratio_nn : ∀ n, 0 ≤ spectralBddThreshold a b δ n / |∫ y, y ∂Q - ∫ y, y ∂P| := fun n ↦ by
    rw [spectralBddThreshold_def]
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    positivity
  refine ho_spec k ?_
  filter_upwards [hk, ho_tend.eventually (eventually_le_nhds hε)] with n hkn ho_le
  have h1 : (1 + o n) * (spectralBddThreshold a b δ n / |∫ y, y ∂Q - ∫ y, y ∂P|) ≤
      (1 + ε) * (spectralBddThreshold a b δ n / |∫ y, y ∂Q - ∫ y, y ∂P|) :=
    mul_le_mul_of_nonneg_right (by linarith) (hratio_nn n)
  exact h1.trans_lt hkn

/-! ### Spectral Detection for Known Densities and Separation Subsets -/

private lemma nullMeasure_map_indicatorWeights (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {B : Set ℝ} (hB : MeasurableSet B) :
    (nullMeasure n P).map (indicatorWeights B) =
      nullMeasure n (P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0) := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hφ : Measurable φ := Measurable.ite hB measurable_const measurable_const
  have hfun : indicatorWeights (n := n) B = fun x e ↦ φ (x e) := by
    funext x e
    rw [indicatorWeights_def]
  rw [hfun, nullMeasure_def, nullMeasure_def]
  exact Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)

private lemma plantedMeasureGiven_map_indicatorWeights (n : ℕ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {B : Set ℝ} (hB : MeasurableSet B)
    (S : Finset (Fin n)) :
    (plantedMeasureGiven P Q S).map (indicatorWeights B) =
      plantedMeasureGiven (P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0)
        (Q.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0) S := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hφ : Measurable φ := Measurable.ite hB measurable_const measurable_const
  have hinst1 : ∀ e : Edge n,
      IsProbabilityMeasure (if e ∈ cliqueEdges S then Q else P) := fun e ↦ by
    split_ifs <;> infer_instance
  have hinst2 : ∀ e : Edge n,
      SigmaFinite ((if e ∈ cliqueEdges S then Q else P).map φ) := fun e ↦ by
    split_ifs <;> infer_instance
  have hfun : indicatorWeights (n := n) B = fun x e ↦ φ (x e) := by
    funext x e
    rw [indicatorWeights_def]
  rw [hfun, plantedMeasureGiven_def, plantedMeasureGiven_def,
    Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
  congr 1
  funext e
  split_ifs <;> rfl

private lemma altMeasure_map_indicatorWeights (n k : ℕ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {B : Set ℝ} (hB : MeasurableSet B) :
    (altMeasure n k P Q).map (indicatorWeights B) =
      altMeasure n k (P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0)
        (Q.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0) := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hF : Measurable (indicatorWeights (n := n) B) := measurable_indicatorWeights n hB
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hF hA, altMeasure_apply, altMeasure_apply]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Measure.map_apply hF hA, plantedMeasureGiven_map_indicatorWeights n P Q hB S]

private lemma testRisk_densitySpectralTest_eq (n k : ℕ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {B : Set ℝ} (hB : MeasurableSet B)
    (τ : ℝ) :
    testRisk (nullMeasure n P) (altMeasure n k P Q) (densitySpectralTest n P B τ) =
      testRisk (nullMeasure n (P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0))
        (altMeasure n k (P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0)
          (Q.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0))
        (spectralTest n (P.real B) τ) := by
  have hF : Measurable (indicatorWeights (n := n) B) := measurable_indicatorWeights n hB
  have hT_true : MeasurableSet {z : Edge n → ℝ | spectralTest n (P.real B) τ z = true} :=
    (measurable_spectralTest n (P.real B) τ) (measurableSet_singleton true)
  have hT_false : MeasurableSet {z : Edge n → ℝ | spectralTest n (P.real B) τ z = false} :=
    (measurable_spectralTest n (P.real B) τ) (measurableSet_singleton false)
  have hpre_true :
      {x : Edge n → ℝ | densitySpectralTest n P B τ x = true} =
        indicatorWeights B ⁻¹' {z : Edge n → ℝ | spectralTest n (P.real B) τ z = true} := rfl
  have hpre_false :
      {x : Edge n → ℝ | densitySpectralTest n P B τ x = false} =
        indicatorWeights B ⁻¹' {z : Edge n → ℝ | spectralTest n (P.real B) τ z = false} := rfl
  rw [testRisk_def, testRisk_def, hpre_true, hpre_false,
    ← nullMeasure_map_indicatorWeights n P hB,
    ← altMeasure_map_indicatorWeights n k P Q hB,
    map_measureReal_apply hF hT_true,
    map_measureReal_apply hF hT_false]

private lemma ae_mem_Icc_zero_one_map_indicator (P : Measure ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0),
      z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hφ : Measurable φ := Measurable.ite hB measurable_const measurable_const
  change ∀ᵐ z ∂(P.map φ), (0 : ℝ) ≤ z ∧ z ≤ 1
  rw [ae_map_iff hφ.aemeasurable measurableSet_Icc]
  refine Eventually.of_forall fun y ↦ ?_
  dsimp [φ]
  split_ifs <;> norm_num

private lemma integral_map_indicator_eq_measureReal (P : Measure ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ z, z ∂(P.map fun y ↦ by classical exact if y ∈ B then (1 : ℝ) else 0) = P.real B := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hφ : Measurable φ := Measurable.ite hB measurable_const measurable_const
  have hind : φ = B.indicator (fun _ ↦ (1 : ℝ)) := by
    funext y
    dsimp [φ]
    rw [Set.indicator_apply]
  change ∫ z, id z ∂(P.map φ) = P.real B
  rw [integral_map hφ.aemeasurable aestronglyMeasurable_id, hind]
  simp only [id_eq]
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]

/-- If `P` and `Q` have densities `p` and `q` with respect to a measure `ν`, then on any
measurable subset `B ⊆ {x | q x < p x}` we have `Q.real B ≤ P.real B`. -/
theorem measureReal_le_of_subset_density_lt {ν P Q : Measure ℝ} [IsFiniteMeasure P]
    {p q : ℝ → ℝ} (hP : P = ν.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = ν.withDensity fun x ↦ ENNReal.ofReal (q x))
    {B : Set ℝ} (hB : MeasurableSet B) (hsub : B ⊆ {x | q x < p x}) :
    Q.real B ≤ P.real B := by
  have hle : Q B ≤ P B := by
    rw [hQ, hP, withDensity_apply _ hB, withDensity_apply _ hB]
    exact lintegral_mono_ae
      ((ae_restrict_mem hB).mono fun x hx ↦ ENNReal.ofReal_le_ofReal (hsub hx).le)
  exact ENNReal.toReal_mono (measure_ne_top P B) hle

/-- Non-asymptotic finite-`n` risk bound for `densitySpectralTest` on an arbitrary measurable
separation set `B`. -/
theorem testRisk_densitySpectralTest_le (n k : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set ℝ} (hB : MeasurableSet B) (hk2 : 2 ≤ k)
    (hgap : 4 * √(Real.log 9 * n + Real.log (4 / δ)) <
      ((k : ℝ) - 1) * ((P.real B - Q.real B) - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ)))) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (densitySpectralTest n P B (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hP_int : ∫ z, z ∂(P.map φ) = P.real B := integral_map_indicator_eq_measureReal P hB
  have hQ_int : ∫ z, z ∂(Q.map φ) = Q.real B := integral_map_indicator_eq_measureReal Q hB
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hdiff_pos : 0 < P.real B - Q.real B := by
    have hτ_nn : 0 ≤ 4 * √(Real.log 9 * n + Real.log (4 / δ)) := by positivity
    have hmul_pos : 0 < ((k : ℝ) - 1) *
        ((P.real B - Q.real B) - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))) :=
      hτ_nn.trans_lt hgap
    have hsub_pos : 0 < (P.real B - Q.real B) - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ)) :=
      pos_of_mul_pos_right hmul_pos hk1_pos.le
    linarith [Real.sqrt_nonneg (2 / (k.choose 2 : ℝ) * Real.log (4 / δ))]
  have habs_eq : |∫ z, z ∂(Q.map φ) - ∫ z, z ∂(P.map φ)| = P.real B - Q.real B := by
    rw [hP_int, hQ_int, abs_sub_comm, abs_of_pos hdiff_pos]
  have hthresh : spectralBddThreshold 0 1 δ n = 4 * √(Real.log 9 * n + Real.log (4 / δ)) := by
    simp [spectralBddThreshold_def]
  have hgap' : spectralBddThreshold 0 1 δ n <
      ((k : ℝ) - 1) * (|∫ z, z ∂(Q.map φ) - ∫ z, z ∂(P.map φ)| -
        (1 - 0) * √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))) := by
    simpa [hthresh, habs_eq] using hgap
  have hmain := testRisk_spectralTest_le_of_bdd_diff_means n k hδ₀ hδ₁
    (ae_mem_Icc_zero_one_map_indicator P hB) (ae_mem_Icc_zero_one_map_indicator Q hB) hk2 hgap'
  rw [hP_int, hthresh] at hmain
  rwa [testRisk_densitySpectralTest_eq n k P Q hB]

/-- `(1 + o(1))` asymptotic spectral detection theorem for `densitySpectralTest` on any
measurable set `B` with `0 < P.real B - Q.real B`. -/
theorem exists_tendsto_zero_densitySpectralTest {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set ℝ} (hB : MeasurableSet B) (hdiff : 0 < P.real B - Q.real B) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ k : ℕ → ℕ,
        (∀ᶠ (n : ℕ) in atTop,
          (1 + o n) *
            (4 * √(Real.log 9 * n + Real.log (4 / δ)) / (P.real B - Q.real B)) < k n) →
        ∀ᶠ (n : ℕ) in atTop,
          testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
            (densitySpectralTest n P B (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  classical
  let φ : ℝ → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hP_int : ∫ z, z ∂(P.map φ) = P.real B := integral_map_indicator_eq_measureReal P hB
  have hQ_int : ∫ z, z ∂(Q.map φ) = Q.real B := integral_map_indicator_eq_measureReal Q hB
  have hμ_ne : ∫ z, z ∂(P.map φ) ≠ ∫ z, z ∂(Q.map φ) := by
    rw [hP_int, hQ_int]
    linarith
  have habs_eq : |∫ z, z ∂(Q.map φ) - ∫ z, z ∂(P.map φ)| = P.real B - Q.real B := by
    rw [hP_int, hQ_int, abs_sub_comm, abs_of_pos hdiff]
  have hthresh : ∀ n, spectralBddThreshold 0 1 δ n =
      4 * √(Real.log 9 * n + Real.log (4 / δ)) := fun n ↦ by
    simp [spectralBddThreshold_def]
  obtain ⟨o, ho_tend, ho_spec⟩ := exists_tendsto_zero_spectral_bdd_diff_means hδ₀ hδ₁
    (ae_mem_Icc_zero_one_map_indicator P hB) (ae_mem_Icc_zero_one_map_indicator Q hB) hμ_ne
  refine ⟨o, ho_tend, fun k hk ↦ ?_⟩
  have hmain := ho_spec k <| by
    refine hk.mono fun n hn ↦ ?_
    dsimp only [φ] at habs_eq
    simpa only [hthresh, habs_eq] using hn
  refine hmain.mono fun n hn ↦ ?_
  dsimp only [φ] at hP_int
  rw [hP_int, hthresh] at hn
  rwa [testRisk_densitySpectralTest_eq n (k n) P Q hB]

/-- Fixed-`ε` asymptotic spectral detection theorem for `densitySpectralTest` on any measurable
set `B` with `0 < P.real B - Q.real B`. -/
theorem eventually_testRisk_densitySpectralTest_le_of_pos {δ ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε : 0 < ε) {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set ℝ} (hB : MeasurableSet B) (hdiff : 0 < P.real B - Q.real B) {k : ℕ → ℕ}
    (hk : ∀ᶠ (n : ℕ) in atTop,
      (1 + ε) * (4 * √(Real.log 9 * n + Real.log (4 / δ)) / (P.real B - Q.real B)) < k n) :
    ∀ᶠ (n : ℕ) in atTop,
      testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (densitySpectralTest n P B (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  obtain ⟨o, ho_tend, ho_spec⟩ := exists_tendsto_zero_densitySpectralTest hδ₀ hδ₁ hB hdiff
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  refine ho_spec k ?_
  filter_upwards [hk, ho_tend.eventually (eventually_le_nhds hε)] with n hkn ho_le
  have hratio_nn : 0 ≤ 4 * √(Real.log 9 * n + Real.log (4 / δ)) / (P.real B - Q.real B) := by
    positivity
  have h1 : (1 + o n) * (4 * √(Real.log 9 * n + Real.log (4 / δ)) / (P.real B - Q.real B)) ≤
      (1 + ε) * (4 * √(Real.log 9 * n + Real.log (4 / δ)) / (P.real B - Q.real B)) :=
    mul_le_mul_of_nonneg_right (by linarith) hratio_nn
  exact h1.trans_lt hkn

private lemma probTvDist_pos_of_ne {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≠ Q) : 0 < probTvDist P Q := by
  refine lt_of_le_of_ne (probTvDist_nonneg P Q) fun h0 ↦ hPQ ?_
  have hmul : (1 / 2 : ℝ) * tvDist P Q = 0 := by
    rw [← probTvDist_def]
    exact h0.symm
  rcases mul_eq_zero.mp hmul with hhalf | htv
  · norm_num at hhalf
  · exact tvDist_eq_zero_iff.mp htv

/-- Non-asymptotic finite-`n` risk bound for `densitySpectralTest` using the Scheffé separation
set `{x | q x < p x}`. -/
theorem testRisk_densitySpectralTest_le_of_known_densities (n k : ℕ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) {ν P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = ν.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = ν.withDensity fun x ↦ ENNReal.ofReal (q x)) (hk2 : 2 ≤ k)
    (hgap : 4 * √(Real.log 9 * n + Real.log (4 / δ)) <
      ((k : ℝ) - 1) * (probTvDist P Q - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ)))) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (densitySpectralTest n P {x | q x < p x}
          (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  have htv := probTvDist_eq_measureReal_sub_of_density hp hq hp0 hq0 hP hQ
  exact testRisk_densitySpectralTest_le n k hδ₀ hδ₁ (measurableSet_lt hq hp) hk2 (htv ▸ hgap)

/-- `(1 + o(1))` asymptotic spectral detection theorem for known densities `p` and `q`. -/
theorem exists_tendsto_zero_spectral_known_densities {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {ν P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = ν.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = ν.withDensity fun x ↦ ENNReal.ofReal (q x)) (hPQ : P ≠ Q) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ k : ℕ → ℕ,
        (∀ᶠ (n : ℕ) in atTop,
          (1 + o n) * (4 * √(Real.log 9 * n + Real.log (4 / δ)) / probTvDist P Q) < k n) →
        ∀ᶠ (n : ℕ) in atTop,
          testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
            (densitySpectralTest n P {x | q x < p x}
              (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  have htv := probTvDist_eq_measureReal_sub_of_density hp hq hp0 hq0 hP hQ
  have hdiff : 0 < P.real {x | q x < p x} - Q.real {x | q x < p x} :=
    htv ▸ probTvDist_pos_of_ne hPQ
  simpa only [htv] using
    exists_tendsto_zero_densitySpectralTest hδ₀ hδ₁ (measurableSet_lt hq hp) hdiff

/-- Fixed-`ε` asymptotic spectral detection theorem for known densities `p` and `q`. -/
theorem eventually_testRisk_densitySpectralTest_le {δ ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε : 0 < ε) {ν P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = ν.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = ν.withDensity fun x ↦ ENNReal.ofReal (q x)) (hPQ : P ≠ Q) {k : ℕ → ℕ}
    (hk : ∀ᶠ (n : ℕ) in atTop,
      (1 + ε) * (4 * √(Real.log 9 * n + Real.log (4 / δ)) / probTvDist P Q) < k n) :
    ∀ᶠ (n : ℕ) in atTop,
      testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (densitySpectralTest n P {x | q x < p x}
          (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ := by
  have htv := probTvDist_eq_measureReal_sub_of_density hp hq hp0 hq0 hP hQ
  have hdiff : 0 < P.real {x | q x < p x} - Q.real {x | q x < p x} :=
    htv ▸ probTvDist_pos_of_ne hPQ
  exact eventually_testRisk_densitySpectralTest_le_of_pos hδ₀ hδ₁ hε (measurableSet_lt hq hp)
    hdiff (by simpa only [← htv] using hk)

end Papers.arxiv_2506_21543
