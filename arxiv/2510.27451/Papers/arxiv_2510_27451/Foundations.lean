module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.EReal.Lattice
public import PaperLib.Probability.ConvexOrder.MultidimStrassen

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Extended-Real Integration and Strict Convexity Uniqueness

This module formalizes extended-real integration, convex-order monotonicity for proper lower
semicontinuous convex extended-real functions, and strict-convexity uniqueness (`\eqref{eq:strict}`)
for Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"*
(`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.erealIntegral`: extended-real Lebesgue integral $\int f\,\mathrm{d}\mu$
  via positive and negative parts.
* `Papers.arxiv_2510_27451.erealIntegral_convexOrder_le`: monotonicity of `erealIntegral` under
  `ConvexOrder` for proper lower semicontinuous convex extended-real functions.
* `Papers.arxiv_2510_27451.StrictConvexEReal`: strict convexity on the effective domain of an
  extended-real function.
* `Papers.arxiv_2510_27451.strictConvexOn_integral_eq_iff`,
  `Papers.arxiv_2510_27451.strictConvexEReal_integral_eq_iff`: strict convexity uniqueness
  (`\eqref{eq:strict}`).

## Source correspondence

* Section `\label{sec:notation}` (`\eqref{eq:strict}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_27451

/-! ### Extended-real integration and affine minorants -/

section ERealIntegral

variable {α : Type*} [MeasurableSpace α]

/-- Extended-real integral $\int_\alpha f\,\mathrm{d}\mu \in [-\infty, +\infty]$, computed via
Lebesgue integrals of positive and negative parts and returning `0` in the indeterminate
$\infty - \infty$ case. -/
noncomputable def erealIntegral (μ : Measure α) (f : α → EReal) : EReal :=
  if ∫⁻ a, (-f a).toENNReal ∂μ = ⊤ then
    if ∫⁻ a, (f a).toENNReal ∂μ = ⊤ then 0 else ⊥
  else
    ((∫⁻ a, (f a).toENNReal ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ a, (-f a).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
lemma erealIntegral_def (μ : Measure α) (f : α → EReal) :
    erealIntegral μ f =
      if ∫⁻ a, (-f a).toENNReal ∂μ = ⊤ then
        if ∫⁻ a, (f a).toENNReal ∂μ = ⊤ then 0 else ⊥
      else
        ((∫⁻ a, (f a).toENNReal ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ a, (-f a).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  unfold erealIntegral; rfl

/-- Pointwise non-negative splitting identity for `x : EReal` above a real value `r : ℝ`. -/
private lemma toENNReal_add_of_le {r : ℝ} {x : EReal} (hr : (r : EReal) ≤ x) :
    x.toENNReal + ENNReal.ofReal (max (-r) 0) =
      (x - (r : EReal)).toENNReal + ENNReal.ofReal (max r 0) + (-x).toENNReal := by
  induction x using EReal.rec with
  | bot => exact absurd hr (not_le.mpr (EReal.bot_lt_coe r))
  | top => simp
  | coe y =>
    have hry : r ≤ y := EReal.coe_le_coe_iff.mp hr
    rw [← EReal.coe_neg y, ← EReal.coe_sub y r, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    have hsub : ENNReal.ofReal (y - r) = ENNReal.ofReal (max (y - r) 0) := by
      simp [max_eq_left (sub_nonneg.mpr hry)]
    have hy_eq : ENNReal.ofReal y = ENNReal.ofReal (max y 0) := by
      rcases le_total 0 y with hy | hy
      · simp [max_eq_left hy]
      · simp [max_eq_right hy, ENNReal.ofReal_of_nonpos hy]
    have hny_eq : ENNReal.ofReal (-y) = ENNReal.ofReal (max (-y) 0) := by
      rcases le_total 0 (-y) with hy | hy
      · simp [max_eq_left hy]
      · simp [max_eq_right hy, ENNReal.ofReal_of_nonpos hy]
    rw [hy_eq, hny_eq, hsub, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
    congr 1
    rcases le_total 0 y with hy | hy <;> rcases le_total 0 r with hr0 | hr0 <;>
      simp only [max_eq_left, max_eq_right, hy, hr0, neg_nonneg.mpr, neg_nonpos.mpr,
        sub_nonneg.mpr hry] <;> linarith

/-- Evaluation of `erealIntegral` on a Bochner-integrable real-valued function. -/
theorem erealIntegral_coe_of_integrable {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun a ↦ (f a : EReal)) = ((∫ a, f a ∂μ : ℝ) : EReal) := by
  let fp : α → ℝ := fun a ↦ max (f a) 0
  let fn : α → ℝ := fun a ↦ max (-f a) 0
  have hfp_int : Integrable fp μ := hf.pos_part
  have hfn_int : Integrable fn μ := hf.neg_part
  have hp_eq : ∫⁻ a, ((f a : EReal)).toENNReal ∂μ = ENNReal.ofReal (∫ a, fp a ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfp_int (ae_of_all μ fun a ↦ le_max_right _ _)]
    refine lintegral_congr_ae (ae_of_all μ fun a ↦ ?_)
    dsimp only
    rw [EReal.real_coe_toENNReal]
    rcases le_total 0 (f a) with h | h
    · simp [fp, max_eq_left h]
    · simp [fp, max_eq_right h, ENNReal.ofReal_of_nonpos h]
  have hn_eq : ∫⁻ a, (-(f a : EReal)).toENNReal ∂μ = ENNReal.ofReal (∫ a, fn a ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfn_int (ae_of_all μ fun a ↦ le_max_right _ _)]
    refine lintegral_congr_ae (ae_of_all μ fun a ↦ ?_)
    dsimp only
    rw [← EReal.coe_neg (f a), EReal.real_coe_toENNReal]
    rcases le_total 0 (-f a) with h | h
    · simp [fn, max_eq_left h]
    · simp [fn, max_eq_right h, ENNReal.ofReal_of_nonpos h]
  rw [erealIntegral_def, hp_eq, hn_eq, ite_eq_right fun h ↦ absurd h ENNReal.ofReal_ne_top]
  have hsub_int : (∫ a, fp a ∂μ) - (∫ a, fn a ∂μ) = ∫ a, f a ∂μ := by
    rw [← integral_sub hfp_int hfn_int]
    refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
    rcases le_total 0 (f a) with h | h
    · simp [fp, fn, h]
    · simp [fp, fn, h]
  have hp_nn : 0 ≤ ∫ a, fp a ∂μ := integral_nonneg fun a ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ a, fn a ∂μ := integral_nonneg fun a ↦ le_max_right _ _
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hp_nn, max_eq_left hn_nn,
    ← EReal.coe_sub, hsub_int]

/-- Evaluation of `erealIntegral` on a nonnegative `EReal`-valued function. -/
lemma erealIntegral_eq_lintegral_of_nonneg {μ : Measure α} {f : α → EReal}
    (hf : ∀ a, 0 ≤ f a) :
    erealIntegral μ f = ((∫⁻ a, (f a).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have hneg : ∀ a, (-f a).toENNReal = 0 := fun a ↦
    EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr (hf a))
  simp [erealIntegral_def, hneg]

/-- Shifting `erealIntegral μ f` by an integrable real minorant `h ≤ f`. -/
theorem erealIntegral_eq_integral_add_lintegral_sub {μ : Measure α} {f : α → EReal}
    {h : α → ℝ} (hf : AEMeasurable f μ) (hh_int : Integrable h μ)
    (hle : ∀ a, (h a : EReal) ≤ f a) :
    erealIntegral μ f =
      ((∫ a, h a ∂μ : ℝ) : EReal) +
        ((∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  let hp : α → ℝ := fun a ↦ max (h a) 0
  let hn : α → ℝ := fun a ↦ max (-h a) 0
  have hhp_int : Integrable hp μ := hh_int.pos_part
  have hhn_int : Integrable hn μ := hh_int.neg_part
  have hp_aem : AEMeasurable (fun a ↦ ENNReal.ofReal (hp a)) μ :=
    hhp_int.aemeasurable.ennreal_ofReal
  have hn_aem : AEMeasurable (fun a ↦ ENNReal.ofReal (hn a)) μ :=
    hhn_int.aemeasurable.ennreal_ofReal
  have hf_neg_aem : AEMeasurable (fun a ↦ (-f a).toENNReal) μ := hf.neg.ereal_toENNReal
  have hneg_le : ∀ a, (-f a).toENNReal ≤ ENNReal.ofReal (hn a) := fun a ↦ by
    have hle_neg : -f a ≤ ((-h a : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hle a)
    calc (-f a).toENNReal ≤ ((-h a : ℝ) : EReal).toENNReal :=
          EReal.toENNReal_le_toENNReal hle_neg
      _ = ENNReal.ofReal (hn a) := by
          rw [EReal.real_coe_toENNReal]
          rcases le_total 0 (-h a) with h0 | h0
          · simp [hn, max_eq_left h0]
          · simp [hn, max_eq_right h0, ENNReal.ofReal_of_nonpos h0]
  have hI_hn : ∫⁻ a, ENNReal.ofReal (hn a) ∂μ = ENNReal.ofReal (∫ a, hn a ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hhn_int (ae_of_all μ fun a ↦ le_max_right _ _)).symm
  have hI_hp : ∫⁻ a, ENNReal.ofReal (hp a) ∂μ = ENNReal.ofReal (∫ a, hp a ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hhp_int (ae_of_all μ fun a ↦ le_max_right _ _)).symm
  have hI_neg_lt : ∫⁻ a, (-f a).toENNReal ∂μ < ⊤ :=
    (lintegral_mono hneg_le).trans_lt (hI_hn ▸ ENNReal.ofReal_lt_top)
  have hI_hp_lt : ∫⁻ a, ENNReal.ofReal (hp a) ∂μ < ⊤ := hI_hp ▸ ENNReal.ofReal_lt_top
  have hI_hn_lt : ∫⁻ a, ENNReal.ofReal (hn a) ∂μ < ⊤ := hI_hn ▸ ENNReal.ofReal_lt_top
  have hsum_eq : (∫⁻ a, (f a).toENNReal ∂μ) + ∫⁻ a, ENNReal.ofReal (hn a) ∂μ =
      (∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ) + ∫⁻ a, ENNReal.ofReal (hp a) ∂μ +
        ∫⁻ a, (-f a).toENNReal ∂μ := by
    rw [← lintegral_add_right' (fun a ↦ (f a).toENNReal) hn_aem,
      ← lintegral_add_right' (fun a ↦ (f a - (h a : EReal)).toENNReal) hp_aem,
      ← lintegral_add_right' _ hf_neg_aem]
    exact lintegral_congr_ae (ae_of_all μ fun a ↦ toENNReal_add_of_le (hle a))
  rw [erealIntegral_def, ite_eq_right fun heq ↦ absurd heq hI_neg_lt.ne]
  have hsub_int : (∫ a, hp a ∂μ) - (∫ a, hn a ∂μ) = ∫ a, h a ∂μ := by
    rw [← integral_sub hhp_int hhn_int]
    refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
    rcases le_total 0 (h a) with h0 | h0
    · simp [hp, hn, h0]
    · simp [hp, hn, h0]
  have hp_nn : 0 ≤ ∫ a, hp a ∂μ := integral_nonneg fun a ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ a, hn a ∂μ := integral_nonneg fun a ↦ le_max_right _ _
  have hsum_ereal :
      ((∫⁻ a, (f a).toENNReal ∂μ : ℝ≥0∞) : EReal) + ((∫ a, hn a ∂μ : ℝ) : EReal) =
        ((∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) +
          ((∫ a, hp a ∂μ : ℝ) : EReal) + ((∫⁻ a, (-f a).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
    have hsum' := congrArg (fun x : ℝ≥0∞ ↦ (x : EReal)) hsum_eq
    simpa only [EReal.coe_ennreal_add, hI_hn, hI_hp, EReal.coe_ennreal_ofReal,
      max_eq_left hn_nn, max_eq_left hp_nn] using hsum'
  by_cases htop : ∫⁻ a, (f a).toENNReal ∂μ = ⊤
  · have htop_sub : ∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ = ⊤ := by
      by_contra hfin
      have h1 : (∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ) + ∫⁻ a, ENNReal.ofReal (hp a) ∂μ +
          ∫⁻ a, (-f a).toENNReal ∂μ < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, hI_hp_lt⟩,
          hI_neg_lt⟩
      rw [← hsum_eq, htop, top_add] at h1
      exact lt_irrefl ⊤ h1
    rw [htop, htop_sub]
    simp [EReal.coe_ennreal_eq_top_iff.mpr, hI_neg_lt.ne]
  · have hfin_sub : ∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ ≠ ⊤ := by
      intro htop_sub
      have h1 := hsum_eq
      rw [htop_sub, top_add, top_add] at h1
      exact htop ((ENNReal.add_eq_top.mp h1).resolve_right hI_hn_lt.ne)
    set A : ℝ := (∫⁻ a, (f a).toENNReal ∂μ).toReal
    set B : ℝ := (∫⁻ a, (-f a).toENNReal ∂μ).toReal
    set C : ℝ := (∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ).toReal
    have hA : ((∫⁻ a, (f a).toENNReal ∂μ : ℝ≥0∞) : EReal) = (A : EReal) := by
      simpa only [A, EReal.toReal_coe_ennreal] using
        (EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr htop) (by simp)).symm
    have hB : ((∫⁻ a, (-f a).toENNReal ∂μ : ℝ≥0∞) : EReal) = (B : EReal) := by
      simpa only [B, EReal.toReal_coe_ennreal] using
        (EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hI_neg_lt.ne) (by simp)).symm
    have hC : ((∫⁻ a, (f a - (h a : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) = (C : EReal) := by
      simpa only [C, EReal.toReal_coe_ennreal] using
        (EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hfin_sub) (by simp)).symm
    rw [hA, hB, hC] at hsum_ereal ⊢
    norm_cast at hsum_ereal ⊢
    linarith

/-- Shifting `erealIntegral μ f` by a constant lower bound `C₀ ≤ f`. -/
theorem erealIntegral_eq_add_lintegral_sub_const {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → EReal} (hf : AEMeasurable f μ) {C₀ : ℝ} (hC : ∀ a, (C₀ : EReal) ≤ f a) :
    erealIntegral μ f =
      ((C₀ * μ.real Set.univ : ℝ) : EReal) +
        ((∫⁻ a, (f a - (C₀ : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have h := erealIntegral_eq_integral_add_lintegral_sub hf (integrable_const C₀) hC
  simpa only [integral_const, smul_eq_mul, mul_comm C₀] using h

/-- Monotonicity of `erealIntegral` when `f` has a finite negative-part integral. -/
theorem erealIntegral_mono {μ : Measure α} {f g : α → EReal}
    (hneg : ∫⁻ a, (-f a).toENNReal ∂μ ≠ ⊤) (hle : ∀ a, f a ≤ g a) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  have hneg_g : ∫⁻ a, (-g a).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hneg (lintegral_mono fun a ↦ ?_)
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hle a))
  rw [erealIntegral_def, erealIntegral_def, ite_eq_right fun h ↦ hneg h,
    ite_eq_right fun h ↦ hneg_g h]
  refine add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun a ↦ EReal.toENNReal_le_toENNReal (hle a)))
    (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun a ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hle a)))))

end ERealIntegral

/-! ### Convex order on `EReal` and strict-convexity uniqueness -/

section ConvexOrderEReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Shifting a proper convex LSC function by a continuous affine minorant `h₀` preserves
convexity of the epigraph, lower semicontinuity, and `≠ ⊥`. -/
private lemma shift_convex_lsc_nonneg {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    {ℓ₀ : E →L[ℝ] ℝ} {c₀ : ℝ} (haff₀ : ∀ x, ((ℓ₀ x + c₀ : ℝ) : EReal) ≤ f x) :
    let f₀ : E → EReal := fun x ↦ f x - ((ℓ₀ x + c₀ : ℝ) : EReal)
    (∀ x, 0 ≤ f₀ x) ∧ Convex ℝ {p : E × ℝ | f₀ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous f₀ ∧ (∀ x, f₀ x ≠ ⊥) := by
  intro f₀
  have hnn : ∀ x, 0 ≤ f₀ x := fun x ↦
    (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr (haff₀ x)
  have hconv : Convex ℝ {p : E × ℝ | f₀ p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, t₁⟩ ht₁ ⟨x₂, t₂⟩ ht₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f₀] at ht₁ ht₂ ⊢
    have h1 : (x₁, t₁ + (ℓ₀ x₁ + c₀)) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      rw [Set.mem_ofPred_eq]
      dsimp only
      have h1a := (EReal.add_le_add_iff_coe_right (ℓ₀ x₁ + c₀)).mpr ht₁
      rwa [sub_eq_add_neg, EReal.neg_coe_add_cancel_right, ← EReal.coe_add] at h1a
    have h2 : (x₂, t₂ + (ℓ₀ x₂ + c₀)) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      rw [Set.mem_ofPred_eq]
      dsimp only
      have h2a := (EReal.add_le_add_iff_coe_right (ℓ₀ x₂ + c₀)).mpr ht₂
      rwa [sub_eq_add_neg, EReal.neg_coe_add_cancel_right, ← EReal.coe_add] at h2a
    have hcv := hf_conv h1 h2 ha hb hab
    rw [Set.mem_ofPred_eq] at hcv
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcv ⊢
    have hlin : a * (ℓ₀ x₁ + c₀) + b * (ℓ₀ x₂ + c₀) = ℓ₀ (a • x₁ + b • x₂) + c₀ := by
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination c₀ * hab
    have hle' : f (a • x₁ + b • x₂) ≤
        ((a * t₁ + b * t₂ + (ℓ₀ (a • x₁ + b • x₂) + c₀) : ℝ) : EReal) := by
      convert hcv using 2
      linarith [hlin]
    rw [← (EReal.add_le_add_iff_coe_right (ℓ₀ (a • x₁ + b • x₂) + c₀)),
      sub_eq_add_neg, EReal.neg_coe_add_cancel_right, ← EReal.coe_add]
    exact hle'
  have hlsc : LowerSemicontinuous f₀ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [Set.mem_preimage, Set.mem_Ioi] at hx
    induction y using EReal.rec with
    | bot =>
      filter_upwards with z
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnn z)
    | top => exact absurd hx not_top_lt
    | coe r =>
      have hx_lt : ((r + (ℓ₀ x + c₀) : ℝ) : EReal) < f x := by
        have hxa := (EReal.add_lt_add_iff_coe_right (ℓ₀ x + c₀)).mpr hx
        dsimp only [f₀] at hxa
        rwa [sub_eq_add_neg, EReal.neg_coe_add_cancel_right, ← EReal.coe_add] at hxa
      obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, r + (ℓ₀ x + c₀) < t ∧ (t : EReal) < f x := by
        induction hfx : f x using EReal.rec with
        | bot => exact absurd (hfx ▸ haff₀ x) (not_le.mpr (EReal.bot_lt_coe _))
        | top => exact ⟨r + (ℓ₀ x + c₀) + 1, lt_add_one _, EReal.coe_lt_top _⟩
        | coe v =>
          rw [hfx, EReal.coe_lt_coe_iff] at hx_lt
          exact ⟨(r + (ℓ₀ x + c₀) + v) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      have hopen_f : {z | (t : EReal) < f z} ∈ 𝓝 x :=
        (hf_lsc.isOpen_preimage t).mem_nhds ht2
      have hcont_h : Continuous fun z ↦ ℓ₀ z + c₀ := ℓ₀.continuous.add continuous_const
      have hopen_h : {z | r + (ℓ₀ z + c₀) < t} ∈ 𝓝 x :=
        (isOpen_lt (continuous_const.add hcont_h) continuous_const).mem_nhds ht1
      filter_upwards [Filter.inter_mem hopen_f hopen_h] with z ⟨hzf, hzh⟩
      dsimp only [f₀]
      rw [Set.mem_preimage, Set.mem_Ioi,
        ← (EReal.add_lt_add_iff_coe_right (ℓ₀ z + c₀)), sub_eq_add_neg,
        EReal.neg_coe_add_cancel_right, ← EReal.coe_add]
      exact lt_trans (EReal.coe_lt_coe_iff.mpr hzh) hzf
  have hbot : ∀ x, f₀ x ≠ ⊥ := fun x ↦ ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnn x))
  exact ⟨hnn, hconv, hlsc, hbot⟩

omit [BorelSpace E] in
/-- Helper lemma: equal integrals of a continuous affine functional under `ConvexOrder`. -/
private lemma integral_affine_eq_of_convexOrder {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    (ℓ₀ : E →L[ℝ] ℝ) (c₀ : ℝ) :
    ∫ x, (ℓ₀ x + c₀) ∂μ = ∫ y, (ℓ₀ y + c₀) ∂ν := by
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have h1 : Integrable (fun x ↦ ℓ₀ x) μ :=
    ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_left.integrable_id
  have h2 : Integrable (fun y ↦ ℓ₀ y) ν :=
    ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_right.integrable_id
  rw [integral_add h1 (integrable_const c₀), integral_add h2 (integrable_const c₀)]
  change ∫ x, ℓ₀ (id x) ∂μ + ∫ x, c₀ ∂μ = ∫ y, ℓ₀ (id y) ∂ν + ∫ y, c₀ ∂ν
  rw [ℓ₀.integral_comp_comm hcx.hasFiniteFirstMoment_left.integrable_id,
    ℓ₀.integral_comp_comm hcx.hasFiniteFirstMoment_right.integrable_id]
  simp only [id_eq]
  rw [hcx.integral_id_eq, integral_const, integral_const, probReal_univ, probReal_univ]

/-- Monotonicity of `erealIntegral` under `ConvexOrder` for proper lower semicontinuous convex
functions `f : E → EReal`. -/
theorem erealIntegral_convexOrder_le {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) :
    erealIntegral μ f ≤ erealIntegral ν f := by
  classical
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  by_cases htop : ∀ x, f x = ⊤
  · have hμ : erealIntegral μ f = ⊤ := by simp [erealIntegral_def, htop, measure_univ]
    have hν : erealIntegral ν f = ⊤ := by simp [erealIntegral_def, htop, measure_univ]
    rw [hμ, hν]
  push Not at htop
  obtain ⟨x₀, hx₀⟩ := htop
  obtain ⟨ℓ₀, c₀, haff₀, _⟩ := TauCeti.exists_affine_le_of_lt hf_conv hf_lsc hf_bot
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt (f x₀).toReal)).trans_eq
      (EReal.coe_toReal hx₀ (hf_bot x₀)))
  let h₀ : E → ℝ := fun x ↦ ℓ₀ x + c₀
  have hh₀_int_μ : Integrable h₀ μ :=
    (ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_left.integrable_id).add (integrable_const c₀)
  have hh₀_int_ν : Integrable h₀ ν :=
    (ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_right.integrable_id).add (integrable_const c₀)
  have hh₀_eq : ∫ x, h₀ x ∂μ = ∫ y, h₀ y ∂ν := integral_affine_eq_of_convexOrder hcx ℓ₀ c₀
  let f₀ : E → EReal := fun x ↦ f x - (h₀ x : EReal)
  obtain ⟨hf₀_nn, hf₀_conv, hf₀_lsc, hf₀_bot⟩ := shift_convex_lsc_nonneg hf_conv hf_lsc haff₀
  rw [erealIntegral_eq_integral_add_lintegral_sub hf_lsc.measurable.aemeasurable hh₀_int_μ haff₀,
    erealIntegral_eq_integral_add_lintegral_sub hf_lsc.measurable.aemeasurable hh₀_int_ν haff₀,
    hh₀_eq]
  refine add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
  change ∫⁻ x, (f₀ x).toENNReal ∂μ ≤ ∫⁻ y, (f₀ y).toENNReal ∂ν
  let W : Set (E × ℝ) := {p : E × ℝ | (p.2 : EReal) < f₀ p.1}
  have hex_aff : ∀ p : E × ℝ, p ∈ W →
      ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ x, ((ℓ x + c : ℝ) : EReal) ≤ f₀ x) ∧ p.2 < ℓ p.1 + c := by
    rintro ⟨x, t⟩ hxt
    simp only [W, Set.mem_ofPred_eq] at hxt
    have hbetween : ∃ t' : ℝ, t < t' ∧ (t' : EReal) < f₀ x := by
      induction hfx : f₀ x using EReal.rec with
      | bot => exact absurd (hfx ▸ hf₀_nn x) (not_le.mpr (EReal.bot_lt_coe 0))
      | top => exact ⟨t + 1, lt_add_one t, EReal.coe_lt_top _⟩
      | coe y =>
        rw [hfx, EReal.coe_lt_coe_iff] at hxt
        exact ⟨(t + y) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    obtain ⟨t', ht', ht'_lt⟩ := hbetween
    obtain ⟨ℓ, c, hle, heq⟩ := TauCeti.exists_affine_le_of_lt hf₀_conv hf₀_lsc hf₀_bot ht'_lt
    exact ⟨ℓ, c, hle, heq ▸ ht'⟩
  let U : E × ℝ → Set (E × ℝ) := fun p ↦
    if hp : p ∈ W then
      {q : E × ℝ | q.2 < (hex_aff p hp).choose q.1 + (hex_aff p hp).choose_spec.choose}
    else ∅
  have hU_open : ∀ p ∈ W, IsOpen (U p) := fun p hp ↦ by
    dsimp only [U]
    split_ifs
    exact isOpen_lt continuous_snd
      ((hex_aff p hp).choose.continuous.comp continuous_fst |>.add continuous_const)
  obtain ⟨T, hTW, hT_cnt, hT_cov⟩ := TopologicalSpace.isOpen_biUnion_countable W U hU_open
  have hW_cov : W ⊆ ⋃ p ∈ T, U p := by
    rw [hT_cov]
    intro ⟨x, t⟩ hxt
    refine mem_iUnion₂.mpr ⟨(x, t), hxt, ?_⟩
    dsimp only [U]
    split_ifs
    exact (hex_aff (x, t) hxt).choose_spec.choose_spec.2
  have hT_nonempty : T.Nonempty := by
    by_contra hTe
    rw [Set.not_nonempty_iff_eq_empty.mp hTe] at hW_cov
    have h0W : (x₀, (-1 : ℝ)) ∈ W :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) (hf₀_nn x₀)
    simpa using hW_cov h0W
  obtain ⟨s, hs_surj⟩ := (Set.countable_iff_exists_surjective hT_nonempty).mp hT_cnt
  let a : ℕ → (E → ℝ) := fun k x ↦
    max 0 ((hex_aff (s k).1 (hTW (s k).2)).choose x +
      (hex_aff (s k).1 (hTW (s k).2)).choose_spec.choose)
  let h : ℕ → E → ℝ := Nat.rec (a 0) (fun n prev x ↦ max (prev x) (a (n + 1) x))
  have ha_conv : ∀ k, ConvexOn ℝ Set.univ (a k) := fun k ↦ by
    let ℓ := (hex_aff (s k).1 (hTW (s k).2)).choose
    let c := (hex_aff (s k).1 (hTW (s k).2)).choose_spec.choose
    have haff_cvx : ConvexOn ℝ Set.univ (fun x : E ↦ ℓ x + c) := by
      refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
      simp only [smul_eq_mul, map_add, map_smul]
      linarith [show u * c + v * c = c by linear_combination c * huv]
    exact (convexOn_const 0 convex_univ).sup haff_cvx
  have ha_cont : ∀ k, Continuous (a k) := fun k ↦
    continuous_const.max
      ((hex_aff (s k).1 (hTW (s k).2)).choose.continuous.add continuous_const)
  have ha_int (m : Measure E) (hm : HasFiniteFirstMoment m) (k : ℕ) : Integrable (a k) m := by
    have := hm.isProbabilityMeasure
    let ℓ := (hex_aff (s k).1 (hTW (s k).2)).choose
    let c := (hex_aff (s k).1 (hTW (s k).2)).choose_spec.choose
    refine ((ℓ.integrable_comp hm.integrable_id).add (integrable_const c)).norm.add
      (integrable_const 0) |>.mono' (ha_cont k).aestronglyMeasurable (ae_of_all m fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 _)]
    have hmax : max 0 (ℓ x + c) ≤ |ℓ x + c| + 0 :=
      (max_le (abs_nonneg _) (le_abs_self _)).trans (by rw [add_zero])
    simpa only [a, Real.norm_eq_abs, Pi.add_apply, id_eq] using hmax
  have hh_conv : ∀ n, ConvexOn ℝ Set.univ (h n) := fun n ↦ by
    induction n with
    | zero => exact ha_conv 0
    | succ n ih => exact ih.sup (ha_conv (n + 1))
  have hh_cont : ∀ n, Continuous (h n) := fun n ↦ by
    induction n with
    | zero => exact ha_cont 0
    | succ n ih => exact ih.max (ha_cont (n + 1))
  have hh_nonneg : ∀ n x, 0 ≤ h n x := fun n x ↦ by
    induction n with
    | zero => exact le_max_left 0 _
    | succ n ih => exact le_max_of_le_left ih
  have hh_int (m : Measure E) (hm : HasFiniteFirstMoment m) (n : ℕ) : Integrable (h n) m := by
    induction n with
    | zero => exact ha_int m hm 0
    | succ n ih =>
      refine (ih.add (ha_int m hm (n + 1))).mono'
        (hh_cont (n + 1)).aestronglyMeasurable (ae_of_all m fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hh_nonneg (n + 1) x)]
      exact max_le (le_add_of_nonneg_right (le_max_left 0 _))
        (le_add_of_nonneg_left (hh_nonneg n x))
  have ha_le_h : ∀ {k n : ℕ} (x : E), k ≤ n → a k x ≤ h n x := by
    intro k n x hkn
    induction n with
    | zero =>
      obtain rfl := Nat.le_zero.mp hkn
      exact le_rfl
    | succ n ih =>
      rcases Nat.of_le_succ hkn with hle | rfl
      · exact (ih hle).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hh_mono : Monotone fun n x ↦ ENNReal.ofReal (h n x) :=
    monotone_nat_of_le_succ fun n x ↦ ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hh_sup : ∀ x, (⨆ n, ENNReal.ofReal (h n x)) = (f₀ x).toENNReal := fun x ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · have hle_n : (h n x : EReal) ≤ f₀ x := by
        induction n with
        | zero =>
          exact max_le (hf₀_nn x)
            ((hex_aff (s 0).1 (hTW (s 0).2)).choose_spec.choose_spec.1 x)
        | succ n ih =>
          exact max_le ih (max_le (hf₀_nn x)
            ((hex_aff (s (n + 1)).1 (hTW (s (n + 1)).2)).choose_spec.choose_spec.1 x))
      calc ENNReal.ofReal (h n x) = ((h n x : EReal)).toENNReal := by rw [EReal.real_coe_toENNReal]
        _ ≤ (f₀ x).toENNReal := EReal.toENNReal_le_toENNReal hle_n
    · by_contra hnot
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (lt_of_not_ge hnot)
      have hr_fin : r < ⊤ := lt_of_lt_of_le hr_lt le_top
      have hrt : ((r.toReal : ℝ) : EReal) < f₀ x := by
        have hcoe : ((r.toReal : ℝ) : EReal) = (r : EReal) := by
          simp [EReal.coe_ennreal_toReal hr_fin.ne]
        rw [hcoe]
        calc (r : EReal) < (((f₀ x).toENNReal : ℝ≥0∞) : EReal) :=
              EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hr_lt
          _ = f₀ x := EReal.coe_toENNReal (hf₀_nn x)
      obtain ⟨p, hpT, hpU⟩ := mem_iUnion₂.mp (hW_cov (show (x, r.toReal) ∈ W from hrt))
      obtain ⟨k, hk⟩ := hs_surj ⟨p, hpT⟩
      have hsp : (s k).1 = p := congrArg Subtype.val hk
      dsimp only [U] at hpU
      split_ifs at hpU with hnp
      · have hlt_k : r.toReal < a k x := by
          refine lt_of_lt_of_le ?_ (le_max_right 0 _)
          simpa only [hsp, Set.mem_ofPred_eq] using hpU
        have hle_k : r ≤ ⨆ n, ENNReal.ofReal (h n x) :=
          calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_fin.ne).symm
            _ ≤ ENNReal.ofReal (a k x) := ENNReal.ofReal_le_ofReal hlt_k.le
            _ ≤ ENNReal.ofReal (h k x) := ENNReal.ofReal_le_ofReal (ha_le_h x le_rfl)
            _ ≤ ⨆ n, ENNReal.ofReal (h n x) := le_iSup (fun n ↦ ENNReal.ofReal (h n x)) k
        exact absurd hle_k (not_le_of_gt hr_gt)
      · exact False.elim (hnp (hTW hpT))
  have hh_meas : ∀ n, Measurable (fun x ↦ ENNReal.ofReal (h n x)) := fun n ↦
    (hh_cont n).measurable.ennreal_ofReal
  simp_rw [← hh_sup]
  rw [lintegral_iSup hh_meas hh_mono, lintegral_iSup hh_meas hh_mono]
  refine iSup_le fun n ↦ le_iSup_of_le n ?_
  have hμn := hh_int μ hcx.hasFiniteFirstMoment_left n
  have hνn := hh_int ν hcx.hasFiniteFirstMoment_right n
  rw [← ofReal_integral_eq_lintegral_ofReal hμn (ae_of_all μ fun x ↦ hh_nonneg n x),
    ← ofReal_integral_eq_lintegral_ofReal hνn (ae_of_all ν fun x ↦ hh_nonneg n x)]
  exact ENNReal.ofReal_le_ofReal (hcx.integral_le (hh_conv n) (hh_cont n) hμn hνn)

/-- Strict convexity on the effective domain `{x | f x ≠ ⊤}` of `f : F → EReal`. -/
def StrictConvexEReal {F : Type*} [AddCommGroup F] [Module ℝ F] (f : F → EReal) : Prop :=
  Convex ℝ {p : F × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ (∀ x, f x ≠ ⊥) ∧
    ∀ ⦃x y : F⦄, f x ≠ ⊤ → f y ≠ ⊤ → x ≠ y → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
      f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y

/-- Definitional unfolding of `StrictConvexEReal`. -/
lemma strictConvexEReal_def {F : Type*} [AddCommGroup F] [Module ℝ F] (f : F → EReal) :
    StrictConvexEReal f =
      (Convex ℝ {p : F × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ (∀ x, f x ≠ ⊥) ∧
        ∀ ⦃x y : F⦄, f x ≠ ⊤ → f y ≠ ⊤ → x ≠ y → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < (a : EReal) * f x + (b : EReal) * f y) := by
  unfold StrictConvexEReal; rfl

/-- Real-valued `StrictConvexOn ℝ Set.univ φ` induces `StrictConvexEReal`. -/
lemma StrictConvexOn.strictConvexEReal {F : Type*} [AddCommGroup F] [Module ℝ F] {φ : F → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) : StrictConvexEReal (fun x ↦ (φ x : EReal)) := by
  refine ⟨?_, fun x ↦ EReal.coe_ne_bot (φ x), fun x y _ _ hxy a b ha hb hab ↦ ?_⟩
  · simpa [EReal.coe_le_coe_iff] using hφ.convexOn.convex_epigraph
  · simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff, smul_eq_mul] using
      hφ.2 trivial trivial hxy ha hb hab

/-- Strict convexity uniqueness for real-valued strictly convex functions:
if $\mu \preceq_c \nu$ and $\int \varphi\,\mathrm{d}\mu = \int \varphi\,\mathrm{d}\nu$, then
$\mu = \nu$. -/
theorem strictConvexOn_integral_eq_iff {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    {φ : E → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ = ∫ y, φ y ∂ν ↔ μ = ν := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.convexOn.continuousOn isOpen_univ)
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx
  have := hπ.isFiniteMeasure
  have hμκ : μ ⊗ₘ π.condKernel = π := hπ.isCoupling.compProd_condKernel
  have hφ_snd : Integrable (fun p : E × E ↦ φ p.2) π :=
    (integrable_map_measure hφ_cont.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rw [← Measure.snd, hπ.snd_eq]; exact hφν)
  have hφ_κ : Integrable (fun p : E × E ↦ φ p.2) (μ ⊗ₘ π.condKernel) := by
    simpa only [hμκ] using hφ_snd
  have hid_snd : Integrable (Prod.snd : E × E → E) (μ ⊗ₘ π.condKernel) := by
    simpa only [hμκ] using hπ.integrable_snd
  have hae_φ : ∀ᵐ x ∂μ, Integrable φ (π.condKernel x) :=
    ((Measure.integrable_compProd_iff hφ_κ.aestronglyMeasurable).mp hφ_κ).1
  have hae_id : ∀ᵐ x ∂μ, Integrable (id : E → E) (π.condKernel x) :=
    ((Measure.integrable_compProd_iff hid_snd.aestronglyMeasurable).mp hid_snd).1
  have h_snd_eq : ∫ y, φ y ∂ν = ∫ p : E × E, φ p.2 ∂(μ ⊗ₘ π.condKernel) := by
    rw [hμκ, ← hπ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable hφ_cont.aestronglyMeasurable]
  have hint_eq : ∫ x, φ x ∂μ = ∫ x, (∫ y, φ y ∂(π.condKernel x)) ∂μ := by
    rw [heq, h_snd_eq, Measure.integral_compProd hφ_κ]
  have hae_ge : ∀ᵐ x ∂μ, φ x ≤ ∫ y, φ y ∂(π.condKernel x) := by
    filter_upwards [hπ.ae_integral_condKernel_eq, hae_id, hae_φ] with x hx_mean hx_id hx_φ
    have havg := hφ.convexOn.map_integral_le hφ_cont.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hx_id hx_φ
    simpa [hx_mean] using havg
  have hint_κ : Integrable (fun x ↦ ∫ y, φ y ∂(π.condKernel x)) μ := by
    rw [Measure.compProd] at hφ_κ
    simpa using hφ_κ.integral_compProd
  have hdiff0 : ∫ x, ((∫ y, φ y ∂(π.condKernel x)) - φ x) ∂μ = 0 := by
    rw [integral_sub hint_κ hφμ, ← hint_eq, sub_self]
  have hae_eq : ∀ᵐ x ∂μ, φ x = ∫ y, φ y ∂(π.condKernel x) := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (hae_ge.mono fun x hx ↦ sub_nonneg.mpr hx)
      (hint_κ.sub hφμ)).mp hdiff0
    exact h0.mono fun x hx ↦ (sub_eq_zero.mp hx).symm
  have hae_dirac : ∀ᵐ x ∂μ, π.condKernel x = Measure.dirac x := by
    filter_upwards [hπ.ae_integral_condKernel_eq, hae_id, hae_φ, hae_eq] with
      x hx_mean hx_id hx_φ hx_int
    rcases hφ.ae_eq_const_or_map_average_lt hφ_cont.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) hx_id hx_φ with hae | hlt
    · have hmap : (π.condKernel x).map (id : E → E) = (π.condKernel x).map (fun _ ↦ x) :=
        Measure.map_congr (hae.mono fun y hy ↦ by simpa [average_eq_integral, hx_mean] using hy)
      simpa [Measure.map_id, Measure.map_const] using hmap
    · simp only [average_eq_integral, id_eq, hx_mean] at hlt
      exact absurd hlt (not_lt_of_ge hx_int.ge)
  ext s hs
  rw [← hπ.snd_eq, Measure.snd, Measure.map_apply measurable_snd hs, ← hμκ,
    Measure.compProd_apply (measurable_snd hs), lintegral_congr_ae (hae_dirac.mono fun x hx ↦ by
      rw [hx, show Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s by ext; simp, Measure.dirac_apply' _ hs])]
  rw [lintegral_indicator hs]
  simp

/-- Strict convexity uniqueness for proper LSC extended-real strictly convex
functions `φ : E → EReal`. -/
theorem strictConvexEReal_integral_eq_iff {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    {φ : E → EReal} (hφ : StrictConvexEReal φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφμ_fin : erealIntegral μ φ < ⊤) :
    erealIntegral μ φ = erealIntegral ν φ ↔ μ = ν := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hnot_all_top : ∃ x₀, φ x₀ ≠ ⊤ := by
    by_contra htop
    push Not at htop
    have : erealIntegral μ φ = ⊤ := by simp [erealIntegral_def, htop, measure_univ]
    exact hφμ_fin.ne this
  obtain ⟨x₀, hx₀⟩ := hnot_all_top
  obtain ⟨ℓ₀, c₀, haff₀, _⟩ := TauCeti.exists_affine_le_of_lt hφ.1 hφ_lsc hφ.2.1
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt (φ x₀).toReal)).trans_eq
      (EReal.coe_toReal hx₀ (hφ.2.1 x₀)))
  let h₀ : E → ℝ := fun x ↦ ℓ₀ x + c₀
  have hh₀_int_μ : Integrable h₀ μ :=
    (ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_left.integrable_id).add (integrable_const c₀)
  have hh₀_int_ν : Integrable h₀ ν :=
    (ℓ₀.integrable_comp hcx.hasFiniteFirstMoment_right.integrable_id).add (integrable_const c₀)
  have hh₀_eq : ∫ x, h₀ x ∂μ = ∫ y, h₀ y ∂ν := integral_affine_eq_of_convexOrder hcx ℓ₀ c₀
  let φ₀ : E → EReal := fun x ↦ φ x - (h₀ x : EReal)
  obtain ⟨hφ₀_nn, hφ₀_conv, hφ₀_lsc, hφ₀_bot⟩ := shift_convex_lsc_nonneg hφ.1 hφ_lsc haff₀
  have hφ₀_strict : StrictConvexEReal φ₀ := by
    refine ⟨hφ₀_conv, hφ₀_bot, fun x y hx hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : φ x ≠ ⊤ := fun ht ↦ hx (by simp [φ₀, ht])
    have hy' : φ y ≠ ⊤ := fun ht ↦ hy (by simp [φ₀, ht])
    have hlt := hφ.2.2 hx' hy' hxy ha hb hab
    have hlin : a * h₀ x + b * h₀ y = h₀ (a • x + b • y) := by
      simp only [h₀, map_add, map_smul, smul_eq_mul]
      linear_combination c₀ * hab
    have h1 : φ₀ (a • x + b • y) + (h₀ (a • x + b • y) : EReal) = φ (a • x + b • y) := by
      dsimp only [φ₀]
      rw [sub_eq_add_neg, EReal.neg_coe_add_cancel_right]
    have h2' : ((a : EReal) * φ₀ x + (b : EReal) * φ₀ y) + (h₀ (a • x + b • y) : EReal) =
        (a : EReal) * φ x + (b : EReal) * φ y := by
      dsimp only [φ₀]
      rw [← EReal.coe_toReal hx' (hφ.2.1 x), ← EReal.coe_toReal hy' (hφ.2.1 y),
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; linarith [hlin]
    rw [← h1, ← h2'] at hlt
    exact (EReal.add_lt_add_iff_coe_right (h₀ (a • x + b • y))).mp hlt
  let g : E → ℝ≥0∞ := fun x ↦ (φ₀ x).toENNReal
  have hg_meas : Measurable g := hφ₀_lsc.measurable.ereal_toENNReal
  have hI_μ : erealIntegral μ φ =
      ((∫ x, h₀ x ∂μ : ℝ) : EReal) + ((∫⁻ x, g x ∂μ : ℝ≥0∞) : EReal) :=
    erealIntegral_eq_integral_add_lintegral_sub hφ_lsc.measurable.aemeasurable hh₀_int_μ haff₀
  have hI_ν : erealIntegral ν φ =
      ((∫ y, h₀ y ∂ν : ℝ) : EReal) + ((∫⁻ y, g y ∂ν : ℝ≥0∞) : EReal) :=
    erealIntegral_eq_integral_add_lintegral_sub hφ_lsc.measurable.aemeasurable hh₀_int_ν haff₀
  rw [hI_μ, hI_ν, hh₀_eq] at heq
  rw [hI_μ] at hφμ_fin
  have hg_eq : ∫⁻ x, g x ∂μ = ∫⁻ y, g y ∂ν := by
    rw [add_comm ((∫ y, h₀ y ∂ν : ℝ) : EReal), add_comm ((∫ y, h₀ y ∂ν : ℝ) : EReal)] at heq
    exact le_antisymm
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp ((EReal.add_le_add_iff_coe_right _).mp heq.le))
      (EReal.coe_ennreal_le_coe_ennreal_iff.mp ((EReal.add_le_add_iff_coe_right _).mp heq.ge))
  have hg_fin : ∫⁻ x, g x ∂μ < ⊤ := by
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop)] at hφμ_fin
    simp at hφμ_fin
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx
  have := hπ.isFiniteMeasure
  have hμκ : μ ⊗ₘ π.condKernel = π := hπ.isCoupling.compProd_condKernel
  have hν_eq_lint : ∫⁻ y, g y ∂ν = ∫⁻ x, (∫⁻ y, g y ∂(π.condKernel x)) ∂μ := by
    have h_snd : ∫⁻ y, g y ∂ν = ∫⁻ p : E × E, g p.2 ∂(μ ⊗ₘ π.condKernel) := by
      rw [hμκ, ← hπ.snd_eq, Measure.snd, lintegral_map hg_meas measurable_snd]
    rw [h_snd, Measure.lintegral_compProd (f := fun p : E × E ↦ g p.2)
      (hg_meas.comp measurable_snd)]
  have hid_snd : Integrable (Prod.snd : E × E → E) (μ ⊗ₘ π.condKernel) := by
    simpa only [hμκ] using hπ.integrable_snd
  have hae_id : ∀ᵐ x ∂μ, Integrable (id : E → E) (π.condKernel x) :=
    ((Measure.integrable_compProd_iff hid_snd.aestronglyMeasurable).mp hid_snd).1
  have hae_ge : ∀ᵐ x ∂μ, g x ≤ ∫⁻ y, g y ∂(π.condKernel x) := by
    filter_upwards [hπ.ae_integral_condKernel_eq, hae_id] with x hx_mean hx_id
    have hcx_x : ConvexOrder (Measure.dirac x) (π.condKernel x) :=
      convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hx_id⟩)
        (by simpa [measureMean_def] using hx_mean)
    have hle := erealIntegral_convexOrder_le hcx_x hφ₀_conv hφ₀_lsc hφ₀_bot
    dsimp only [g]
    rw [erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
      erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hle
    simpa only [lintegral_dirac' x (f := fun a ↦ (φ₀ a).toENNReal) hg_meas] using hle
  have hae_int_eq : ∀ᵐ x ∂μ, g x = ∫⁻ y, g y ∂(π.condKernel x) := by
    have hdiff0 : ∫⁻ x, ((∫⁻ y, g y ∂(π.condKernel x)) - g x) ∂μ = 0 := by
      rw [lintegral_sub hg_meas hg_fin.ne hae_ge, ← hν_eq_lint, ← hg_eq, tsub_self]
    have h0 := (lintegral_eq_zero_iff
      ((Measurable.lintegral_kernel hg_meas).sub hg_meas)).mp hdiff0
    filter_upwards [hae_ge, h0] with x hge hsub
    exact le_antisymm hge (tsub_eq_zero_iff_le.mp hsub)
  have hae_gx_lt : ∀ᵐ x ∂μ, g x < ⊤ := ae_lt_top hg_meas hg_fin.ne
  have hae_dirac : ∀ᵐ x ∂μ, π.condKernel x = Measure.dirac x := by
    filter_upwards [hπ.ae_integral_condKernel_eq, hae_id, hae_int_eq, hae_gx_lt] with
      x hx_mean hx_id hx_eq hx_lt
    by_contra hne_dirac
    have hnot_ae : ¬ (id : E → E) =ᵐ[π.condKernel x] Function.const E x := fun hae ↦
      hne_dirac (by
        have hmap : (π.condKernel x).map (id : E → E) = (π.condKernel x).map (fun _ ↦ x) :=
          Measure.map_congr hae
        simpa [Measure.map_id, Measure.map_const] using hmap)
    rcases ae_eq_const_or_exists_average_ne_compl hx_id with hae_const | ⟨t, ht, h0, h0', hne⟩
    · exact hnot_ae (by simpa [average_eq_integral, hx_mean] using hae_const)
    · let κ := π.condKernel x
      let κ₁ : Measure E := (κ t)⁻¹ • κ.restrict t
      let κ₂ : Measure E := (κ tᶜ)⁻¹ • κ.restrict tᶜ
      have hκt_top : κ t ≠ ⊤ := measure_ne_top κ t
      have hκc_top : κ tᶜ ≠ ⊤ := measure_ne_top κ tᶜ
      have : IsProbabilityMeasure κ₁ :=
        ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
          ENNReal.inv_mul_cancel h0 hκt_top]⟩
      have : IsProbabilityMeasure κ₂ :=
        ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
          ENNReal.inv_mul_cancel h0' hκc_top]⟩
      set x₁ : E := ⨍ y in t, y ∂κ
      set x₂ : E := ⨍ y in tᶜ, y ∂κ
      have hx₁_int : Integrable id κ₁ := hx_id.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h0)
      have hx₂_int : Integrable id κ₂ :=
        hx_id.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h0')
      have hx₁_mean : ∫ y, y ∂κ₁ = x₁ := by
        simp only [κ₁, x₁, setAverage_eq, integral_smul_measure, ENNReal.toReal_inv,
          measureReal_def]
      have hx₂_mean : ∫ y, y ∂κ₂ = x₂ := by
        simp only [κ₂, x₂, setAverage_eq, integral_smul_measure, ENNReal.toReal_inv,
          measureReal_def]
      have hcx₁ : ConvexOrder (Measure.dirac x₁) κ₁ :=
        convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hx₁_int⟩)
          hx₁_mean
      have hcx₂ : ConvexOrder (Measure.dirac x₂) κ₂ :=
        convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hx₂_int⟩)
          hx₂_mean
      have hle₁ : g x₁ ≤ (κ t)⁻¹ * ∫⁻ y in t, g y ∂κ := by
        have h := erealIntegral_convexOrder_le hcx₁ hφ₀_conv hφ₀_lsc hφ₀_bot
        dsimp only [g]
        rw [erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
          erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
          EReal.coe_ennreal_le_coe_ennreal_iff] at h
        simpa only [κ₁, lintegral_smul_measure,
          lintegral_dirac' x₁ (f := fun a ↦ (φ₀ a).toENNReal) hg_meas, smul_eq_mul] using h
      have hle₂ : g x₂ ≤ (κ tᶜ)⁻¹ * ∫⁻ y in tᶜ, g y ∂κ := by
        have h := erealIntegral_convexOrder_le hcx₂ hφ₀_conv hφ₀_lsc hφ₀_bot
        dsimp only [g]
        rw [erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
          erealIntegral_eq_lintegral_of_nonneg (f := φ₀) hφ₀_nn,
          EReal.coe_ennreal_le_coe_ennreal_iff] at h
        simpa only [κ₂, lintegral_smul_measure,
          lintegral_dirac' x₂ (f := fun a ↦ (φ₀ a).toENNReal) hg_meas, smul_eq_mul] using h
      have hmul₁ : κ t * g x₁ ≤ ∫⁻ y in t, g y ∂κ := by
        calc κ t * g x₁ ≤ κ t * ((κ t)⁻¹ * ∫⁻ y in t, g y ∂κ) := mul_le_mul_right hle₁ _
          _ = ∫⁻ y in t, g y ∂κ := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hκt_top, one_mul]
      have hmul₂ : κ tᶜ * g x₂ ≤ ∫⁻ y in tᶜ, g y ∂κ := by
        calc κ tᶜ * g x₂ ≤ κ tᶜ * ((κ tᶜ)⁻¹ * ∫⁻ y in tᶜ, g y ∂κ) := mul_le_mul_right hle₂ _
          _ = ∫⁻ y in tᶜ, g y ∂κ := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel h0' hκc_top, one_mul]
      have hsum_κ : (∫⁻ y in t, g y ∂κ) + (∫⁻ y in tᶜ, g y ∂κ) = g x := by
        rw [lintegral_add_compl g ht, hx_eq]
      have hx₁_top : φ₀ x₁ ≠ ⊤ := fun htop ↦ by
        have hg1 : g x₁ = ⊤ := by simp [g, htop]
        have hm1 : κ t * g x₁ = ⊤ := by rw [hg1, ENNReal.mul_top h0]
        have htop' : g x = ⊤ := by
          rw [← hsum_κ]
          exact top_unique (le_trans (le_add_of_le_left (hm1 ▸ hmul₁)) le_rfl)
        exact hx_lt.ne htop'
      have hx₂_top : φ₀ x₂ ≠ ⊤ := fun htop ↦ by
        have hg2 : g x₂ = ⊤ := by simp [g, htop]
        have hm2 : κ tᶜ * g x₂ = ⊤ := by rw [hg2, ENNReal.mul_top h0']
        have htop' : g x = ⊤ := by
          rw [← hsum_κ]
          exact top_unique (le_trans (le_add_of_le_right (hm2 ▸ hmul₂)) le_rfl)
        exact hx_lt.ne htop'
      let a : ℝ := (κ t).toReal
      let b : ℝ := (κ tᶜ).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos h0 hκt_top
      have hb_pos : 0 < b := ENNReal.toReal_pos h0' hκc_top
      have hab : a + b = 1 := by
        rw [← ENNReal.toReal_add hκt_top hκc_top, measure_add_measure_compl ht, measure_univ,
          ENNReal.toReal_one]
      have hx_id' : Integrable (fun y : E ↦ y) κ := hx_id
      have hx_comb : a • x₁ + b • x₂ = x := by
        rw [← hx_mean, ← integral_add_compl ht hx_id']
        have ha1 : a • x₁ = ∫ y in t, y ∂κ := by
          simp [a, x₁, setAverage_eq, smul_smul, measureReal_def, mul_inv_cancel₀ ha_pos.ne']
        have hb1 : b • x₂ = ∫ y in tᶜ, y ∂κ := by
          simp [b, x₂, setAverage_eq, smul_smul, measureReal_def, mul_inv_cancel₀ hb_pos.ne']
        rw [ha1, hb1]
      have hstrict := hφ₀_strict.2.2 hx₁_top hx₂_top hne ha_pos hb_pos hab
      rw [hx_comb] at hstrict
      have hsum_le : κ t * g x₁ + κ tᶜ * g x₂ ≤ g x := by
        rw [← hsum_κ]
        exact add_le_add hmul₁ hmul₂
      have hsum_ereal :
          (a : EReal) * φ₀ x₁ + (b : EReal) * φ₀ x₂ ≤ φ₀ x := by
        have hsum_er := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_le
        dsimp only [g, a, b] at hsum_er ⊢
        rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
          ← EReal.coe_ennreal_toReal hκt_top, ← EReal.coe_ennreal_toReal hκc_top,
          EReal.coe_toENNReal (hφ₀_nn x₁), EReal.coe_toENNReal (hφ₀_nn x₂),
          EReal.coe_toENNReal (hφ₀_nn x)] at hsum_er
        exact hsum_er
      exact absurd hstrict (not_lt_of_ge hsum_ereal)
  ext s hs
  rw [← hπ.snd_eq, Measure.snd, Measure.map_apply measurable_snd hs, ← hμκ,
    Measure.compProd_apply (measurable_snd hs), lintegral_congr_ae (hae_dirac.mono fun x hx ↦ by
      rw [hx, show Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s by ext; simp, Measure.dirac_apply' _ hs])]
  rw [lintegral_indicator hs]
  simp

end ConvexOrderEReal

end Papers.arxiv_2510_27451
