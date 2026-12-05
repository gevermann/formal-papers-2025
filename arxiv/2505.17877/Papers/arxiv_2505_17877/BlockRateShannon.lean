module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Tensorization
public import Papers.arxiv_2505_17877.UnifiedBound

import PaperLib.InformationTheory.Entropy.AdditiveNoise
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# General Non-i.i.d. Block-Rate and Asymptotic-Rate Shannon Bounds

Generalizes Sections 4 and 6 bounds of `arXiv:2505.17877v1` beyond Gaussian and i.i.d. assumptions
under standard Lean axioms: zero-mean $\alpha = 0$ bound, multivariate shear bridge and differential
entropy subadditivity, trajectory mutual information and LTI/loudspeaker DPIs, and finite-block and
asymptotic rate entropy-power / $\mathrm{NMSE}_{\mathrm{dB}}$ bounds.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. General Zero-Mean Zero-Mutual-Information Bound (No Gaussianity Needed) -/
section ZeroMeanMutualInfoZero
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **General zero-mean $\alpha = 0$ boundary bound** (without Gaussianity): if
$d(0), e(0) \in L^2(\mu)$, $\mathbb{E}[d(0)] = 0$, and $I(y(0); d(0)) = 0$, then
$\sigma_d^2 \le \sigma_e^2$. -/
theorem processPower_le_of_mutualInfo_eq_zero {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hd : Measurable (d 0)) (hy : Measurable (y 0))
    (hf : Measurable f) (hd2 : MemLp (d 0) 2 μ) (hmean : ∫ ω, d 0 ω ∂μ = 0)
    (he2 : MemLp (residualError d y f 0) 2 μ) (hI0 : cancellationMutualInfo y d μ 0 = 0) :
    processPower d μ ≤ processPower (residualError d y f) μ := by
  let g : Ω → ℝ := f ∘ y 0
  have hg2 : MemLp g 2 μ := (show g = fun ω ↦ d 0 ω - residualError d y f 0 ω from funext fun ω ↦
    by dsimp only [g, Function.comp_apply, residualError_apply]; ring) ▸ hd2.sub he2
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable
    (hf.comp hy).aemeasurable).mp (((cancellationMutualInfo_eq_zero_iff_indepFun hy.aemeasurable
      hd.aemeasurable).mp hI0).comp hf measurable_id).symm
  have hprod_zero : ∫ ω, d 0 ω * g ω ∂μ = 0 := by
    rw [← integral_map (hd.prodMk (hf.comp hy)).aemeasurable
        (continuous_fst.mul continuous_snd).aestronglyMeasurable (f := fun p : ℝ × ℝ ↦ p.1 * p.2),
      hmap, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), show ∫ x : ℝ, x ∂(μ.map (d 0)) =
        ∫ ω, d 0 ω ∂μ from integral_map hd.aemeasurable aestronglyMeasurable_id, hmean, zero_mul]
  have hcross : Integrable (fun ω ↦ 2 * (d 0 ω * g ω)) μ := (hd2.integrable_mul hg2).const_mul 2
  rw [processPower_apply, processPower_apply, show (fun ω ↦ (residualError d y f 0 ω) ^ 2) =
      fun ω ↦ (d 0 ω) ^ 2 - 2 * (d 0 ω * g ω) + (g ω) ^ 2 by
      ext ω; dsimp only [g, Function.comp_apply, residualError_apply]; ring,
    integral_add (f := fun ω ↦ (d 0 ω) ^ 2 - 2 * (d 0 ω * g ω)) (g := fun ω ↦ (g ω) ^ 2)
      (hd2.integrable_sq.sub hcross) hg2.integrable_sq, integral_sub (f := fun ω ↦ (d 0 ω) ^ 2)
      (g := fun ω ↦ 2 * (d 0 ω * g ω)) hd2.integrable_sq hcross,
    integral_const_mul, hprod_zero, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
end ZeroMeanMutualInfoZero

/-! ### 2. General Multivariate Shear Bridge and Differential Entropy Subadditivity -/
section MultivariateShearBridge
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multivariate shear measurable equivalence $(x, z) \mapsto (x - F(z), z)$. -/
@[expose] def blockShearEquiv {β : Type*} [MeasurableSpace β] (N : ℕ) (F : β → (Fin N → ℝ))
    (hF : Measurable F) : (Fin N → ℝ) × β ≃ᵐ (Fin N → ℝ) × β where
  toFun p := (p.1 - F p.2, p.2)
  invFun p := (p.1 + F p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_fst.sub (hF.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hF.comp measurable_snd)).prodMk measurable_snd
@[simp, grind =] lemma blockShearEquiv_apply {β : Type*} [MeasurableSpace β] (N : ℕ)
    (F : β → (Fin N → ℝ)) (hF : Measurable F) (p : (Fin N → ℝ) × β) :
    blockShearEquiv N F hF p = (p.1 - F p.2, p.2) := rfl
@[simp, grind =] lemma blockShearEquiv_symm_apply {β : Type*} [MeasurableSpace β] (N : ℕ)
    (F : β → (Fin N → ℝ)) (hF : Measurable F) (p : (Fin N → ℝ) × β) :
    (blockShearEquiv N F hF).symm p = (p.1 + F p.2, p.2) := rfl
@[simp] lemma snd_comp_blockShearEquiv {β : Type*} [MeasurableSpace β] (N : ℕ)
    (F : β → (Fin N → ℝ)) (hF : Measurable F) : Prod.snd ∘ blockShearEquiv N F hF = Prod.snd := rfl

private lemma map_add_pi_volume (N : ℕ) (c : Fin N → ℝ) :
    (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).map (fun x : Fin N → ℝ ↦ x + c) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ) := by
  have hmap (i : Fin N) : (volume : Measure ℝ).map (fun r : ℝ ↦ r + c i) = volume :=
    map_add_right_eq_self volume (c i)
  have (i : Fin N) : SigmaFinite ((volume : Measure ℝ).map (fun r : ℝ ↦ r + c i)) := by
    rw [hmap i]; infer_instance
  change (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).map
      (fun x i ↦ (fun r : ℝ ↦ r + c i) (x i)) = _
  rw [Measure.pi_map_pi fun i ↦ (measurable_add_const (c i)).aemeasurable]; simp_rw [hmap]

/-- The multivariate shear equivalence preserves $\mathrm{volume}^{\otimes N} \otimes \nu$. -/
theorem map_blockShearEquiv_pi_volume_prod {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [SigmaFinite ν] (N : ℕ) (F : β → (Fin N → ℝ)) (hF : Measurable F) :
    ((Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).prod ν).map (blockShearEquiv N F hF) =
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).prod ν := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (blockShearEquiv N F hF).measurable (hs.prod ht),
    Measure.prod_apply_symm ((blockShearEquiv N F hF).measurable (hs.prod ht))]
  have hfiber (y : β) : (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
      ((fun x : Fin N → ℝ ↦ (x, y)) ⁻¹' (blockShearEquiv N F hF ⁻¹' (s ×ˢ t))) =
      t.indicator (fun _ ↦ (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) s) y := by
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy, show (fun x : Fin N → ℝ ↦ (x, y)) ⁻¹' (blockShearEquiv N F hF ⁻¹'
          (s ×ˢ t)) = (fun x : Fin N → ℝ ↦ x + -F y) ⁻¹' s from by ext x; simp [hy, sub_eq_add_neg],
        ← Measure.map_apply (measurable_add_const (-F y)) hs, map_add_pi_volume]
    · rw [Set.indicator_of_notMem hy, show (fun x : Fin N → ℝ ↦ (x, y)) ⁻¹'
        (blockShearEquiv N F hF ⁻¹' (s ×ˢ t)) = ∅ from by ext x; simp [hy], measure_empty]
  simp_rw [hfiber, lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ]

private lemma neZero_pi_volume (N : ℕ) :
    NeZero (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) := ⟨fun h0 ↦ by
  have hu : (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) Set.univ = 0 := by simp [h0]
  rw [Measure.pi_univ, Finset.prod_const, Finset.card_fin, Real.volume_univ] at hu
  cases N <;> simp at hu⟩

private lemma tilted_pi_volume_eq_gaussianReal (N : ℕ) :
    Integrable (fun x : Fin N → ℝ ↦ Real.exp (-(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2))
        (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) ∧
      (∫ x : Fin N → ℝ, Real.exp (-(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))) = (Real.sqrt (2 * Real.pi)) ^ N ∧
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).tilted
          (fun x : Fin N → ℝ ↦ -(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2) =
        Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := by
  let g := gaussianPDFReal 0 1
  have hg_nn := gaussianPDFReal_nonneg 0 1
  have hg_int : Integrable g volume := by
    simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero).mp (integrable_const (1 : ℝ))
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp1 (r : ℝ) : Real.exp (-r ^ 2 / 2) = Real.sqrt (2 * Real.pi) * g r := by
    simp only [g, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul]
  have hexp_pt (x : Fin N → ℝ) : Real.exp (-(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2) =
      (Real.sqrt (2 * Real.pi)) ^ N * ∏ i : Fin N, g (x i) := by
    rw [Finset.mul_sum, Real.exp_sum, show (Real.sqrt (2 * Real.pi)) ^ N =
      ∏ _ : Fin N, Real.sqrt (2 * Real.pi) from by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← hexp1 (x i)]; congr 1; ring
  have hZ_pi : (∫ x : Fin N → ℝ, Real.exp (-(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2)
      ∂(Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))) = (Real.sqrt (2 * Real.pi)) ^ N := by
    simp_rw [hexp_pt, integral_const_mul, integral_fintype_prod_eq_pow g, Fintype.card_fin]
    rw [show ∫ r : ℝ, g r = 1 from integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_pow, mul_one]
  refine ⟨((Integrable.fintype_prod fun _ : Fin N ↦ hg_int).const_mul _).congr
    (ae_of_all _ fun x ↦ (hexp_pt x).symm), hZ_pi, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  dsimp only [MeasureTheory.Measure.tilted]
  simp_rw [hZ_pi, hexp_pt, mul_div_cancel_left₀ _ (pow_ne_zero N hpi_pos.ne')]
  have hind (x : Fin N → ℝ) : Set.indicator (Set.univ.pi s)
      (fun y : Fin N → ℝ ↦ ENNReal.ofReal (∏ i : Fin N, g (y i))) x =
      ENNReal.ofReal (∏ i : Fin N, (s i).indicator g (x i)) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]; exact congrArg ENNReal.ofReal
        (Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) g).symm)
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp (by simpa only [Set.mem_pi, Set.mem_univ,
        forall_true_left] using hx)
      rw [Set.indicator_of_notMem hx,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _),
        ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i ↦ hg_int.indicator
      (hs i)) (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ hg_nn _) _), integral_fintype_prod_eq_prod (fun i : Fin N ↦ (s i).indicator g),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [integral_indicator (hs i), ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (ae_of_all _ fun _ ↦ hg_nn _), gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (hs i), gaussianPDF_def]

private lemma tilted_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [SigmaFinite m] (ν : Measure β) [IsProbabilityMeasure ν] (φ : α → ℝ)
    (hφ : Measurable φ) (hf : Integrable (fun x ↦ Real.exp (φ x)) m) :
    Integrable (fun p : α × β ↦ Real.exp (φ p.1)) (m.prod ν) ∧
      (∫ p : α × β, Real.exp (φ p.1) ∂(m.prod ν)) = (∫ x : α, Real.exp (φ x) ∂m) ∧
      (m.prod ν).tilted (fun p : α × β ↦ φ p.1) = (m.tilted φ).prod ν := by
  have hZ : ∫ p : α × β, Real.exp (φ p.1) ∂(m.prod ν) = ∫ x : α, Real.exp (φ x) ∂m := by
    rw [show (fun p : α × β ↦ Real.exp (φ p.1)) = fun p ↦ Real.exp (φ p.1) * (1 : ℝ) from
      funext fun _ ↦ (mul_one _).symm, integral_prod_mul (f := fun x : α ↦ Real.exp (φ x))
      (g := fun _ : β ↦ (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
  refine ⟨hf.comp_fst ν, hZ, ?_⟩
  change (m.prod ν).withDensity _ = (m.withDensity _).prod ν
  conv_rhs => rw [show ν = ν.withDensity (fun _ : β ↦ (1 : ℝ≥0∞)) from withDensity_one.symm,
    prod_withDensity ((hφ.exp.div_const _).ennreal_ofReal) measurable_const]
  rw [hZ]; simp_rw [mul_one]

/-- **Exact multivariate relative differential-entropy / mutual-information bridge on
$\mathbb{R}^N \times \beta$**. -/
theorem relDiffEntropy_pi_volume_prod_snd_eq_sub_mutualInfo {N : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure ((Fin N → ℝ) × β)) [IsProbabilityMeasure ρ]
    (h2 : ∀ i : Fin N, MemLp (fun p : (Fin N → ℝ) × β ↦ p.1 i) 2 ρ) :
    relDiffEntropy ((Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).prod ρ.snd) ρ =
      relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) ρ.fst -
        (mutualInfo ρ : EReal) := by
  let m₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)
  let γ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let φ : (Fin N → ℝ) → ℝ := fun x ↦ -(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2
  have : NeZero m₁ := neZero_pi_volume N
  have : NeZero (m₁.prod ρ.snd) := ⟨fun h0 ↦ by
    have hu : (m₁.prod ρ.snd) Set.univ = 0 := by simp [h0]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Finset.prod_const,
      Finset.card_fin, Real.volume_univ, measure_univ, mul_one] at hu; cases N <;> simp at hu⟩
  obtain ⟨hf1, hZ1, htilt1⟩ := tilted_pi_volume_eq_gaussianReal N
  obtain ⟨hf_m, hZ_m, htilt_m⟩ := tilted_prod_fst m₁ ρ.snd φ (by fun_prop) hf1
  have hφ_fst : Integrable φ ρ.fst := (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_map_measure ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr (h2 i).integrable_sq).const_mul _
  have hB_ne_bot := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hf1 hφ_fst
  have hb1 := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m₁) (μ := ρ.fst) hf1 hφ_fst
  have hbm := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m₁.prod ρ.snd) (μ := ρ) hf_m
    ((integrable_map_measure hφ_fst.1 measurable_fst.aemeasurable).mp hφ_fst)
  rw [htilt1, hZ1, probReal_univ, one_mul, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    EReal.add_sub_cancel_right] at hb1
  rw [htilt_m, htilt1, hZ_m, hZ1, (integral_map measurable_fst.aemeasurable hφ_fst.1).symm,
    ← Measure.fst, probReal_univ, one_mul, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    EReal.add_sub_cancel_right] at hbm
  let c : ℝ := -(∫ x : Fin N → ℝ, φ x ∂ρ.fst) + Real.log ((Real.sqrt (2 * Real.pi)) ^ N)
  have hcancel := congrArg (fun z : EReal ↦ z - (c : EReal)) (show
      TauCeti.boltzmannEntropy (m₁.prod ρ.snd) ρ + (c : EReal) =
        (mutualInfo ρ : EReal) + TauCeti.boltzmannEntropy m₁ ρ.fst + (c : EReal) by
    rw [← show (klDiv ρ (γ.prod ρ.snd) : EReal) = TauCeti.boltzmannEntropy (m₁.prod ρ.snd) ρ + c
        by rw [hbm]; simp only [c, φ, EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, add_assoc],
      add_assoc, ← show (klDiv ρ.fst γ : EReal) = TauCeti.boltzmannEntropy m₁ ρ.fst + c by
        rw [hb1]; simp only [c, φ, EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, add_assoc],
      klDiv_prod_snd_eq_mutualInfo_add ρ γ, EReal.coe_ennreal_add])
  rw [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hcancel
  have hneg := congrArg Neg.neg hcancel
  rwa [← relDiffEntropy_def, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inr hB_ne_bot),
    sub_eq_add_neg, ← relDiffEntropy_def, add_comm, ← sub_eq_add_neg] at hneg

/-- **Multivariate $N$-block entropy reduction inequality**:
$H(d(0), \dots, d(N-1)) - I(Z; d(0), \dots, d(N-1)) \le H(e)$ for $e_i = d(i) - F(Z)_i$. -/
theorem blockDisturbanceEntropy_sub_mutualInfo_le {β : Type*} [MeasurableSpace β] {N : ℕ}
    {Z : Ω → β} {F : β → (Fin N → ℝ)} {d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : Measurable Z) (hF : Measurable F) (hd : ∀ i : Fin N, Measurable (d i))
    (hd2 : ∀ i : Fin N, MemLp (d i) 2 μ)
    (he2 : ∀ i : Fin N, MemLp (fun ω ↦ d i ω - F (Z ω) i) 2 μ) :
    blockDisturbanceEntropy d μ N - (mutualInfoRV Z (fun ω (i : Fin N) ↦ d i ω) μ : EReal) ≤
      relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
        (μ.map fun ω (i : Fin N) ↦ d i ω - F (Z ω) i) := by
  let dVec : Ω → (Fin N → ℝ) := fun ω i ↦ d i ω
  let eVec : Ω → (Fin N → ℝ) := fun ω i ↦ d i ω - F (Z ω) i
  have hd_vec : Measurable dVec := measurable_pi_iff.mpr hd
  have he_vec : Measurable eVec :=
    measurable_pi_iff.mpr fun i ↦ (hd i).sub ((measurable_pi_apply i).comp (hF.comp hZ))
  let ρ : Measure ((Fin N → ℝ) × β) := μ.map fun ω ↦ (dVec ω, Z ω)
  let ρe : Measure ((Fin N → ℝ) × β) := μ.map fun ω ↦ (eVec ω, Z ω)
  have hinv : relDiffEntropy ((Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).prod ρe.snd) ρe =
      relDiffEntropy ((Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)).prod ρ.snd) ρ := by
    rw [show ρe = ρ.map (blockShearEquiv N F hF) from by dsimp only [ρ, ρe]; rw [Measure.map_map
          (blockShearEquiv N F hF).measurable (hd_vec.prodMk hZ)]; rfl,
      show (ρ.map (blockShearEquiv N F hF)).snd = ρ.snd from by rw [Measure.snd, Measure.map_map
        measurable_snd (blockShearEquiv N F hF).measurable, snd_comp_blockShearEquiv,
          ← Measure.snd]]
    nth_rw 1 [← map_blockShearEquiv_pi_volume_prod ρ.snd N F hF]
    exact relDiffEntropy_map_measurableEquiv (blockShearEquiv N F hF)
  rw [relDiffEntropy_pi_volume_prod_snd_eq_sub_mutualInfo ρe (fun i ↦ (memLp_map_measure_iff
      ((measurable_pi_apply i).comp measurable_fst).aestronglyMeasurable
      (he_vec.prodMk hZ).aemeasurable).mpr (he2 i)),
    relDiffEntropy_pi_volume_prod_snd_eq_sub_mutualInfo ρ (fun i ↦ (memLp_map_measure_iff
      ((measurable_pi_apply i).comp measurable_fst).aestronglyMeasurable
      (hd_vec.prodMk hZ).aemeasurable).mpr (hd2 i)), show ρ.fst = μ.map dVec from by
      rw [Measure.fst, Measure.map_map measurable_fst (hd_vec.prodMk hZ)]; rfl, show ρe.fst =
      μ.map eVec from by rw [Measure.fst, Measure.map_map measurable_fst (he_vec.prodMk hZ)]; rfl,
    show mutualInfo ρ = mutualInfoRV Z dVec μ from by
      rw [mutualInfoRV_comm hZ.aemeasurable hd_vec.aemeasurable, mutualInfoRV_def],
    ← blockDisturbanceEntropy_apply] at hinv
  rw [← hinv]; exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ∑ i ∈ s, (c i : EReal) = ((∑ i ∈ s, c i : ℝ) : EReal) :=
  (map_sum (⟨⟨((↑) : ℝ → EReal), rfl⟩, EReal.coe_add⟩ : ℝ →+ EReal) c s).symm
private lemma coe_ennreal_sum_ereal {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞) :
    ∑ i ∈ s, (c i : EReal) = ((∑ i ∈ s, c i : ℝ≥0∞) : EReal) :=
  (map_sum (⟨⟨((↑) : ℝ≥0∞ → EReal), rfl⟩, EReal.coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) c s).symm
private lemma neg_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → EReal) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    -(∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.neg_add (Or.inl (hf a
        (Finset.mem_insert_self a s))) (Or.inr (Finset.sum_induction f (· ≠ ⊥)
          (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp) hs)), sub_eq_add_neg, ih hs]

/-- **Subadditivity of multivariate differential entropy**:
$h_{\mathrm{volume}^{\otimes N}}(\rho) \le \sum_{i=0}^{N-1} h(\rho_i)$. -/
theorem relDiffEntropy_pi_volume_le_sum_diffEntropy {N : ℕ} (ρ : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ρ] (h2 : ∀ i : Fin N, MemLp (fun x : Fin N → ℝ ↦ x i) 2 ρ) :
    InformationTheory.relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) ρ ≤
      ∑ i : Fin N, InformationTheory.diffEntropy (ρ.map (Function.eval i)) := by
  let m₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)
  let φ : (Fin N → ℝ) → ℝ := fun x ↦ -(2⁻¹ : ℝ) * ∑ i : Fin N, (x i) ^ 2
  have : NeZero m₁ := neZero_pi_volume N
  obtain ⟨hf1, hZ1, htilt1⟩ := tilted_pi_volume_eq_gaussianReal N
  have hsq (i : Fin N) : Integrable (fun x : Fin N → ℝ ↦ (x i) ^ 2) ρ := (h2 i).integrable_sq
  have hb := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m₁) (μ := ρ) hf1
    ((integrable_finsetSum Finset.univ fun i _ ↦ hsq i).const_mul _)
  rw [htilt1, hZ1, probReal_univ, one_mul, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    EReal.add_sub_cancel_right] at hb
  have hkl_le : ∑ i : Fin N, (klDiv (ρ.map (Function.eval i)) (gaussianReal 0 1) : EReal) ≤
      (klDiv ρ (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) : EReal) := by
    rw [coe_ennreal_sum_ereal]; exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by
      rw [klDiv_pi_eq_multiInfo_add_sum ρ (fun _ : Fin N ↦ gaussianReal 0 1)]; exact le_add_self)
  let c : Fin N → ℝ := fun i ↦ 2⁻¹ * ∫ x : Fin N → ℝ, (x i) ^ 2 ∂ρ + 2⁻¹ * Real.log (2 * Real.pi)
  have hcoord (i : Fin N) : (klDiv (ρ.map (Function.eval i)) (gaussianReal 0 1) : EReal) =
      -diffEntropy (ρ.map (Function.eval i)) + (c i : EReal) := by
    rw [klDiv_gaussianReal_eq_neg_diffEntropy_add ((memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_pi_apply i).aemeasurable).mpr (h2 i)) 0 one_ne_zero,
      integral_map (μ := ρ) (measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).aemeasurable
        (by fun_prop)]
    simp only [c, NNReal.coe_one, mul_one, sub_zero]
  let C : ℝ := -(∫ x : Fin N → ℝ, φ x ∂ρ) + Real.log ((Real.sqrt (2 * Real.pi)) ^ N)
  have hC_eq : ∑ i : Fin N, c i = C := by
    dsimp only [c, C, φ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← integral_finsetSum Finset.univ fun i _ ↦ hsq i,
      integral_const_mul, Real.log_pow, Real.log_sqrt (by positivity)]; ring
  simp_rw [hcoord] at hkl_le
  rw [Finset.sum_add_distrib, coe_sum_ereal, hC_eq, hb,
    show TauCeti.boltzmannEntropy m₁ ρ - ↑(∫ x : Fin N → ℝ, -2⁻¹ * ∑ i : Fin N, x i ^ 2 ∂ρ) +
      ↑(Real.log (Real.sqrt (2 * Real.pi) ^ N)) = TauCeti.boltzmannEntropy m₁ ρ + (C : EReal) by
      simp only [C, φ, EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, add_assoc]] at hkl_le
  have hneg := EReal.neg_le_neg_iff.mpr (by
    simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_sub hkl_le (le_refl (C : EReal)) :
      ∑ i : Fin N, -diffEntropy (ρ.map (Function.eval i)) ≤ TauCeti.boltzmannEntropy m₁ ρ)
  rwa [← relDiffEntropy_def, neg_sum_ereal Finset.univ _ fun i _ h ↦
      diffEntropy_ne_top_of_memLp_two ((memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_pi_apply i).aemeasurable).mpr (h2 i)) (by simpa using congrArg Neg.neg h),
    Finset.sum_congr rfl fun i _ ↦ neg_neg _] at hneg
end MultivariateShearBridge

/-! ### 3. General Non-i.i.d. Finite-Block and Asymptotic Rate Shannon & Unified Bounds -/
section BlockRateBounds
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint $N$-block trajectory mutual information $I(y(\cdot); d(0), \dots, d(N-1))$. -/
@[expose] noncomputable def blockTrajectoryMutualInfo (y d : ℤ → Ω → ℝ) (μ : Measure Ω)
    (N : ℕ) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (fun ω (i : Fin N) ↦ d i ω) μ
lemma blockTrajectoryMutualInfo_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockTrajectoryMutualInfo y d μ = fun N ↦
      mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (fun ω (i : Fin N) ↦ d i ω) μ := rfl
@[simp, grind =] lemma blockTrajectoryMutualInfo_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    blockTrajectoryMutualInfo y d μ N =
      mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (fun ω (i : Fin N) ↦ d i ω) μ := rfl

/-- Finite-block average trajectory mutual information rate
$\frac{1}{N} I(y(\cdot); d(0), \dots, d(N-1))$. -/
@[expose] noncomputable def blockTrajectoryMutualInfoAvg (y d : ℤ → Ω → ℝ) (μ : Measure Ω)
    (N : ℕ) : ℝ := (N : ℝ)⁻¹ * (blockTrajectoryMutualInfo y d μ N).toReal
lemma blockTrajectoryMutualInfoAvg_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockTrajectoryMutualInfoAvg y d μ =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * (blockTrajectoryMutualInfo y d μ N).toReal := rfl
@[simp, grind =] lemma blockTrajectoryMutualInfoAvg_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω)
    (N : ℕ) : blockTrajectoryMutualInfoAvg y d μ N =
      (N : ℝ)⁻¹ * (blockTrajectoryMutualInfo y d μ N).toReal := rfl

private lemma blockCancellationMutualInfo_comp_le {y d : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hy : ∀ k : ℤ, Measurable (y k))
    (hd : ∀ i : Fin N, Measurable (d i)) {f : ℤ → Ω → ℝ} {Φ : (ℤ → ℝ) → (Fin N → ℝ)}
    (hΦ : Measurable Φ) (hcomp : (fun ω (i : Fin N) ↦ f i ω) = Φ ∘ (fun ω (k : ℤ) ↦ y k ω)) :
    blockCancellationMutualInfo f d μ N ≤ blockTrajectoryMutualInfo y d μ N := by
  rw [blockCancellationMutualInfo_apply, blockTrajectoryMutualInfo_apply, hcomp,
    show (fun ω (i : Fin N) ↦ d i ω) = id ∘ (fun ω (i : Fin N) ↦ d i ω) from rfl]
  exact mutualInfoRV_comp_le (measurable_pi_iff.mpr hy).aemeasurable
    (measurable_pi_iff.mpr hd).aemeasurable hΦ measurable_id

/-- Block mutual information is bounded above by block trajectory mutual information. -/
theorem blockCancellationMutualInfo_le_blockTrajectoryMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hy : ∀ k : ℤ, Measurable (y k))
    (hd : ∀ i : Fin N, Measurable (d i)) :
    blockCancellationMutualInfo y d μ N ≤ blockTrajectoryMutualInfo y d μ N :=
  blockCancellationMutualInfo_comp_le hy hd
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℤ)) rfl

/-- **Block Data Processing Inequality for LTI Secondary Paths**. -/
theorem blockCancellationMutualInfo_antiNoiseLTI_le_blockTrajectoryMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℤ → ℝ) {N : ℕ}
    (hy : ∀ k : ℤ, Measurable (y k)) (hd : ∀ i : Fin N, Measurable (d i)) :
    blockCancellationMutualInfo (antiNoiseLTI s y) d μ N ≤ blockTrajectoryMutualInfo y d μ N :=
  blockCancellationMutualInfo_comp_le hy hd (measurable_pi_iff.mpr fun i ↦ Measurable.tsum fun k ↦
    measurable_const.mul (measurable_pi_apply ((i : ℤ) - k)))
    (by ext ω i; rw [antiNoiseLTI_apply, ltiFilter_apply]; rfl)

/-- **Block Data Processing Inequality for Loudspeaker + LTI Secondary Paths**. -/
theorem blockCancellationMutualInfo_antiNoiseWithSpeaker_le_blockTrajectoryMutualInfo
    {y d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℤ → ℝ) {fLS : ℝ → ℝ}
    (hfLS : Measurable fLS) {N : ℕ} (hy : ∀ k : ℤ, Measurable (y k))
    (hd : ∀ i : Fin N, Measurable (d i)) :
    blockCancellationMutualInfo (antiNoiseWithSpeaker s fLS y) d μ N ≤
      blockTrajectoryMutualInfo y d μ N :=
  blockCancellationMutualInfo_comp_le hy hd (measurable_pi_iff.mpr fun i ↦ Measurable.tsum fun k ↦
    measurable_const.mul (hfLS.comp (measurable_pi_apply ((i : ℤ) - k))))
    (by ext ω i; rw [antiNoiseWithSpeaker_apply, ltiFilter_apply]; rfl)

private lemma blockDisturbanceEntropy_ne_top_of_memLp {d : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hd : ∀ i : Fin N, Measurable (d i))
    (hd2 : ∀ i : Fin N, MemLp (d i) 2 μ) : blockDisturbanceEntropy d μ N ≠ ⊤ := by
  have hρ_2 (i : Fin N) : MemLp (fun x : Fin N → ℝ ↦ x i) 2 (μ.map fun ω (i : Fin N) ↦ d i ω) :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_iff.mpr hd).aemeasurable).mpr (hd2 i)
  exact ne_top_of_le_ne_top (Finset.sum_induction (s := Finset.univ) (fun i : Fin N ↦ diffEntropy
      ((μ.map fun ω (j : Fin N) ↦ d j ω).map (Function.eval i))) (· ≠ ⊤)
    (fun _ _ ↦ EReal.add_ne_top) (by simp) fun i _ ↦ diffEntropy_ne_top_of_memLp_two
    ((memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mpr
      (hρ_2 i))) (by simpa only [blockDisturbanceEntropy_apply] using
        relDiffEntropy_pi_volume_le_sum_diffEntropy _ hρ_2)

/-- **General (Non-i.i.d.) Finite-Block Exponential Shannon Entropy-Power Lower Bound**. -/
theorem shannon_exp_error_power_lower_bound_block {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) (hd : ∀ i : Fin N, Measurable (d i))
    (hy : ∀ i : Fin N, Measurable (y i)) (hf : Measurable f) (hd2 : ∀ i : Fin N, MemLp (d i) 2 μ)
    (he2 : ∀ i : Fin N, MemLp (residualError d y f i) 2 μ)
    (hH_bot : blockDisturbanceEntropy d μ N ≠ ⊥)
    (hI_top : blockCancellationMutualInfo y d μ N ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * (blockDisturbanceEntropyAvg d μ N -
        blockCancellationMutualInfoAvg y d μ N)) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, (residualError d y f i ω) ^ 2 ∂μ := by
  have he_vec : Measurable (fun ω (i : Fin N) ↦ residualError d y f i ω) :=
    measurable_pi_iff.mpr fun i ↦ (hd i).sub (hf.comp (hy i))
  have hchain : blockDisturbanceEntropy d μ N - (blockCancellationMutualInfo y d μ N : EReal) ≤
      ∑ i : Fin N, diffEntropy (μ.map (residualError d y f i)) := by
    have hsub := relDiffEntropy_pi_volume_le_sum_diffEntropy (μ.map fun ω (i : Fin N) ↦
      residualError d y f i ω) fun i ↦ (memLp_map_measure_iff (measurable_pi_apply
        i).aestronglyMeasurable he_vec.aemeasurable).mpr (he2 i)
    simp_rw [Measure.map_map (measurable_pi_apply _) he_vec] at hsub
    exact (blockDisturbanceEntropy_sub_mutualInfo_le (Z := fun ω (i : Fin N) ↦ y i ω)
      (F := fun z i ↦ f (z i)) (measurable_pi_iff.mpr hy) (measurable_pi_iff.mpr fun i ↦
        hf.comp (measurable_pi_apply i)) hd hd2 he2).trans hsub
  have hcoe_eq : (((blockDisturbanceEntropy d μ N).toReal - (blockCancellationMutualInfo y d μ
      N).toReal : ℝ) : EReal) = blockDisturbanceEntropy d μ N - (blockCancellationMutualInfo y d μ
        N : EReal) := by
    rw [EReal.coe_sub, EReal.coe_toReal (blockDisturbanceEntropy_ne_top_of_memLp hd hd2) hH_bot,
      EReal.coe_ennreal_toReal hI_top]
  have hD_pos (i : Fin N) : 0 < ∫ ω, (residualError d y f i ω) ^ 2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
    have hme : Measurable (residualError d y f i) := (hd i).sub (hf.comp (hy i))
    have hid2 : MemLp id 2 (μ.map (residualError d y f i)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hme.aemeasurable).mpr (he2 i)
    have hvar0 : Var[id; μ.map (residualError d y f i)] = 0 := le_antisymm (by
      rw [variance_eq_sub hid2, integral_map hme.aemeasurable (aestronglyMeasurable_id.pow 2)]
      simp only [Pi.pow_apply, id_eq]
      linarith [sq_nonneg (∫ x : ℝ, x ∂(μ.map (residualError d y f i)))]) (variance_nonneg _ _)
    classical
    rw [show (∑ j : Fin N, diffEntropy (μ.map (residualError d y f j))) = ⊥ from by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        diffEntropy_of_variance_id_eq_zero hid2 hvar0, EReal.bot_add], ← hcoe_eq] at hchain
    exact absurd (le_bot_iff.mp hchain) (EReal.coe_ne_bot _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg_le : 2 * (blockDisturbanceEntropyAvg d μ N - blockCancellationMutualInfoAvg y d μ N) ≤
      ∑ i : Fin N, (N : ℝ)⁻¹ • Real.log (2 * Real.pi * Real.exp 1 *
        ∫ ω, (residualError d y f i ω) ^ 2 ∂μ) := by
    have hsum_le : ((blockDisturbanceEntropy d μ N).toReal - (blockCancellationMutualInfo y d μ
        N).toReal : ℝ) ≤ ∑ i : Fin N, 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          ∫ ω, (residualError d y f i ω) ^ 2 ∂μ) := by
      rw [← EReal.coe_le_coe_iff, hcoe_eq, ← coe_sum_ereal]
      exact hchain.trans (Finset.sum_le_sum fun i _ ↦ disturbanceEntropy_le_of_integral_sq_pos
        ((hd i).sub (hf.comp (hy i))) (he2 i) (hD_pos i))
    rw [blockDisturbanceEntropyAvg_apply, blockCancellationMutualInfoAvg_apply, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ (N : ℝ)⁻¹
      by positivity)) (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq ?_
    simp only [Finset.mul_sum, smul_eq_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlog_le : 2 * (blockDisturbanceEntropyAvg d μ N - blockCancellationMutualInfoAvg y d μ N) ≤
      Real.log (2 * Real.pi * Real.exp 1 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, (residualError d y f i ω) ^ 2 ∂μ)) :=
    havg_le.trans ((strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin N ↦ (N : ℝ)⁻¹) (p := fun i : Fin N ↦ 2 * Real.pi * Real.exp 1 *
        ∫ ω, (residualError d y f i ω) ^ 2 ∂μ) (fun _ _ ↦ by positivity)
      (by simp [mul_inv_cancel₀ hN_pos.ne']) (fun i _ ↦ Set.mem_Ioi.mpr (mul_pos (by positivity)
        (hD_pos i)))).trans_eq (congrArg Real.log (by
          simp only [smul_eq_mul, ← Finset.mul_sum]; ring)))
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (mul_pos (by positivity) (mul_pos (inv_pos.mpr hN_pos)
    (Finset.sum_pos (fun i _ ↦ hD_pos i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)))] at hexp
  rw [one_div_mul_eq_div]; exact (div_le_iff₀' (by positivity)).mpr hexp

/-- **General (Non-i.i.d.) Finite-Block Exponential Shannon Lower Bound on `processPower`**. -/
theorem shannon_exp_processPower_lower_bound_block {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) (hd : ∀ i : Fin N, Measurable (d i))
    (hy : ∀ i : Fin N, Measurable (y i)) (hf : Measurable f) (hd2 : ∀ i : Fin N, MemLp (d i) 2 μ)
    (he_wss : IsZeroMeanWSS (residualError d y f) μ) (hH_bot : blockDisturbanceEntropy d μ N ≠ ⊥)
    (hI_top : blockCancellationMutualInfo y d μ N ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * (blockDisturbanceEntropyAvg d μ N -
        blockCancellationMutualInfoAvg y d μ N)) ≤ processPower (residualError d y f) μ := by
  have hbase := shannon_exp_error_power_lower_bound_block hN hd hy hf hd2
    (fun i ↦ he_wss.memLp (i : ℤ)) hH_bot hI_top
  simp_rw [he_wss.integral_sq_eq_processPower] at hbase
  rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr hN.ne')] at hbase

/-- **General (Non-i.i.d.) Finite-Block Shannon Unified Lower Bound on Residual Error Power**. -/
theorem unified_error_power_lower_bound_block_trajectory_shannon {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ ↦ |autoCorr d μ τ|)) (hy_sum : Summable (fun τ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ ↦ |crossCorr d y μ τ|)) (p : ℤ → ℝ) {s : ℤ → ℝ}
    (hs : Summable (fun k ↦ |s k|)) {N : ℕ} (hN : 0 < N) (hd : ∀ i : Fin N, Measurable (d i))
    (hy : ∀ k : ℤ, Measurable (y k)) (hH_bot : blockDisturbanceEntropy d μ N ≠ ⊥)
    (hI_top : blockTrajectoryMutualInfo y d μ N ≠ ⊤) :
    max ((1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * (blockDisturbanceEntropyAvg d μ N -
        blockTrajectoryMutualInfoAvg y d μ N))) (uncancelablePower p s d μ) ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ := by
  have hdpi := blockCancellationMutualInfo_antiNoiseLTI_le_blockTrajectoryMutualInfo (μ := μ)
    s hy hd
  have hsh := shannon_exp_processPower_lower_bound_block hN hd (fun i ↦ measurable_antiNoiseLTI s hy
    (i : ℤ)) measurable_id (fun i ↦ hdy.1.memLp (i : ℤ)) (hdy.residualErrorLTI hs) hH_bot
    (ne_top_of_le_ne_top hI_top hdpi)
  rw [residualError_eq_residualErrorLTI_of_id] at hsh
  exact max_le ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hI_top hdpi) (by positivity))
      _) (by norm_num))) (by positivity)).trans hsh)
    (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs)

/-- **General Finite-Block Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$**. -/
theorem unified_nmseDB_lower_bound_block_trajectory_shannon {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ ↦ |autoCorr d μ τ|)) (hy_sum : Summable (fun τ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ ↦ |crossCorr d y μ τ|)) (p : ℤ → ℝ) {s : ℤ → ℝ}
    (hs : Summable (fun k ↦ |s k|)) {N : ℕ} (hN : 0 < N) (hd : ∀ i : Fin N, Measurable (d i))
    (hy : ∀ k : ℤ, Measurable (y k)) (hH_bot : blockDisturbanceEntropy d μ N ≠ ⊥)
    (hI_top : blockTrajectoryMutualInfo y d μ N ≠ ⊤) (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (blockDisturbanceEntropyAvg d μ N - blockTrajectoryMutualInfoAvg y d μ N))))
      (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hpow := hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  refine max_le (toDecibels_mono (by positivity) ?_)
    (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)
  rw [nmse_apply, le_div_iff₀ hpow]
  refine (le_of_eq (by have hne := hpow.ne'; field_simp)).trans ((le_max_left _ _).trans
    (unified_error_power_lower_bound_block_trajectory_shannon
      hdy hd_sum hy_sum hdy_sum p hs hN hd hy hH_bot hI_top))

private lemma tendsto_shannon_exp_avg {d y : ℤ → Ω → ℝ} {μ : Measure Ω} {H_rate I_rate : ℝ}
    (c : ℝ) (hH : Tendsto (blockDisturbanceEntropyAvg d μ) atTop (𝓝 H_rate))
    (hI : Tendsto (blockTrajectoryMutualInfoAvg y d μ) atTop (𝓝 I_rate)) :
    Tendsto (fun N : ℕ ↦ c * Real.exp (2 * (blockDisturbanceEntropyAvg d μ N -
      blockTrajectoryMutualInfoAvg y d μ N))) atTop (𝓝 (c * Real.exp (2 * (H_rate - I_rate)))) :=
  tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hH.sub hI)))

/-- **Asymptotic Entropy-Rate / Mutual-Information-Rate Shannon Lower Bound on `processPower`**. -/
theorem shannon_exp_processPower_lower_bound_rate {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hd : ∀ n : ℕ, Measurable (d n))
    (hy : ∀ k : ℤ, Measurable (y k)) (hf : Measurable f) (hd2 : ∀ n : ℕ, MemLp (d n) 2 μ)
    (he_wss : IsZeroMeanWSS (residualError d y f) μ) {H_rate I_rate : ℝ}
    (hH_tend : Tendsto (blockDisturbanceEntropyAvg d μ) atTop (𝓝 H_rate))
    (hI_tend : Tendsto (blockTrajectoryMutualInfoAvg y d μ) atTop (𝓝 I_rate))
    (hfin : ∀ᶠ N in atTop, blockDisturbanceEntropy d μ N ≠ ⊥ ∧
      blockTrajectoryMutualInfo y d μ N ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * (H_rate - I_rate)) ≤
      processPower (residualError d y f) μ := by
  refine le_of_tendsto (tendsto_shannon_exp_avg _ hH_tend hI_tend) ?_
  filter_upwards [eventually_gt_atTop 0, hfin] with N hN ⟨hH_bot, hI_top⟩
  have hdpi := blockCancellationMutualInfo_le_blockTrajectoryMutualInfo (μ := μ) (N := N)
    hy (fun i ↦ hd i.1)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hI_top hdpi) (by positivity)) _) (by norm_num)))
    (by positivity)).trans (shannon_exp_processPower_lower_bound_block hN (fun i ↦ hd i.1)
      (fun i ↦ hy (i : ℤ)) hf (fun i ↦ hd2 i.1) he_wss hH_bot (ne_top_of_le_ne_top hI_top hdpi))

/-- **Asymptotic Rate Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$**. -/
theorem unified_nmseDB_lower_bound_rate_trajectory_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ ↦ |autoCorr d μ τ|)) (hy_sum : Summable (fun τ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ ↦ |crossCorr d y μ τ|)) (p : ℤ → ℝ) {s : ℤ → ℝ}
    (hs : Summable (fun k ↦ |s k|)) (hd : ∀ n : ℕ, Measurable (d n))
    (hy : ∀ k : ℤ, Measurable (y k)) {H_rate I_rate : ℝ}
    (hH_tend : Tendsto (blockDisturbanceEntropyAvg d μ) atTop (𝓝 H_rate))
    (hI_tend : Tendsto (blockTrajectoryMutualInfoAvg y d μ) atTop (𝓝 I_rate))
    (hfin : ∀ᶠ N in atTop, blockDisturbanceEntropy d μ N ≠ ⊥ ∧
      blockTrajectoryMutualInfo y d μ N ≠ ⊤) (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (H_rate - I_rate))))
      (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hpow := hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  refine max_le ?_ (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)
  rw [toDecibels_apply, Real.logb]
  refine le_of_tendsto ((tendsto_const_nhds (x := (10 : ℝ))).mul (((Real.continuousAt_log
    (by positivity)).tendsto.comp (tendsto_shannon_exp_avg (1 / (2 * Real.pi * Real.exp 1 *
      processPower d μ)) hH_tend hI_tend)).div_const (Real.log 10))) ?_
  filter_upwards [eventually_gt_atTop 0, hfin] with N hN ⟨hH_bot, hI_top⟩
  simpa only [toDecibels_apply, Real.logb, Function.comp_apply] using le_trans (le_max_left _ _)
    (unified_nmseDB_lower_bound_block_trajectory_shannon hdy hd_sum hy_sum hdy_sum p hs hN
      (fun i ↦ hd i.1) hy hH_bot hI_top hpos)
end BlockRateBounds
end Papers.arxiv_2505_17877
