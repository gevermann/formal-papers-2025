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

public import Papers.arxiv_2510_27451.Foundations
public import Papers.arxiv_2510_27451.VectorProkhorov
public import Papers.arxiv_2510_27451.ZolotarevBridge

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Perspective Cost, Dual Minorants, and Infinitary Envelope for `m2otFunctional`

This module provides the positively $1$-homogeneous perspective integrand, the extended-real
bi-martingale cost functional `m2otFunctional`, the bounded continuous affine minorant family
`AdmissibleAffineBCF`, boundary `⊤` characterizations, and a countable minorant envelope
converging pointwise to `c` on `(X × Y) × E` for Proposition `\ref{prop:lsc}` in Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.perspectiveCost`,
  `Papers.arxiv_2510_27451.perspectiveCost_pos_smul`,
  `Papers.arxiv_2510_27451.perspectiveCost_convex`: perspective integrand $g(x, y; t, w)$.
* `Papers.arxiv_2510_27451.m2otFunctional`: extended-real bi-martingale cost functional on
  `BimartingaleMeasurePair E`.
* `Papers.arxiv_2510_27451.AdmissibleAffineBCF`,
  `Papers.arxiv_2510_27451.affineDualSup`: Fenchel dual affine minorant supremum.
* `Papers.arxiv_2510_27451.affineDualSup_eq_top_of_negPart_ne_zero`,
  `Papers.arxiv_2510_27451.affineDualSup_eq_top_of_posPart_compl_ne_zero`,
  `Papers.arxiv_2510_27451.affineDualSup_eq_top_of_not_ac`,
  `Papers.arxiv_2510_27451.exists_countable_bcf_minorants`: dual boundary and envelope lemmas.

## Source correspondence

* Section `\label{ssec:existence}` (`prop:lsc`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Jordan decomposition and `erealIntegral` a.e. helpers -/

section Helpers

/-- A nonnegative finite measure has trivial negative Jordan part. -/
lemma toSignedMeasure_toJordanDecomposition_negPart {α : Type*} [MeasurableSpace α]
    (γ : Measure α) [IsFiniteMeasure γ] :
    γ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let j : JordanDecomposition α := ⟨γ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = γ.toSignedMeasure := by
    rw [JordanDecomposition.toSignedMeasure]; simp [j]
  have hdec := j.toJordanDecomposition_toSignedMeasure
  rw [hj] at hdec; rw [hdec]

/-- A nonnegative finite measure is the positive Jordan part of its signed measure. -/
lemma toSignedMeasure_toJordanDecomposition_posPart {α : Type*} [MeasurableSpace α]
    (γ : Measure α) [IsFiniteMeasure γ] :
    γ.toSignedMeasure.toJordanDecomposition.posPart = γ := by
  let j : JordanDecomposition α := ⟨γ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = γ.toSignedMeasure := by
    rw [JordanDecomposition.toSignedMeasure]; simp [j]
  have hdec := j.toJordanDecomposition_toSignedMeasure
  rw [hj] at hdec; rw [hdec]

/-- Helper: reconstruct `p.gamma = posPart.toSignedMeasure` whenever `negPart = 0`. -/
lemma eq_posPart_toSignedMeasure_of_negPart_eq_zero {α : Type*} [MeasurableSpace α]
    {s : SignedMeasure α} (hneg : s.toJordanDecomposition.negPart = 0) :
    s = s.toJordanDecomposition.posPart.toSignedMeasure := by
  ext B hBm
  have h1 : s B = s.toJordanDecomposition.posPart.toSignedMeasure B -
      s.toJordanDecomposition.negPart.toSignedMeasure B := by
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    rfl
  rw [h1, Measure.toSignedMeasure_apply_measurable hBm,
    Measure.toSignedMeasure_apply_measurable hBm, hneg]
  simp

/-- Congruence of `erealIntegral` under almost-everywhere equality. -/
lemma erealIntegral_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → EReal} (h : f =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g := by
  have hp : ∫⁻ a, (f a).toENNReal ∂μ = ∫⁻ a, (g a).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun a ha ↦ congrArg EReal.toENNReal ha)
  have hn : ∫⁻ a, (-f a).toENNReal ∂μ = ∫⁻ a, (-g a).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun a ha ↦ congrArg (fun x : EReal ↦ (-x).toENNReal) ha)
  rw [erealIntegral_def, erealIntegral_def, hp, hn]

/-- Almost-everywhere monotonicity of `erealIntegral` when `f` has finite negative part. -/
lemma erealIntegral_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → EReal} (hneg : ∫⁻ a, (-f a).toENNReal ∂μ ≠ ⊤) (hle : ∀ᵐ a ∂μ, f a ≤ g a) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  have hneg_g : ∫⁻ a, (-g a).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hneg (lintegral_mono_ae (hle.mono fun a ha ↦ ?_))
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr ha)
  rw [erealIntegral_def, erealIntegral_def, ite_eq_right fun h ↦ hneg h,
    ite_eq_right fun h ↦ hneg_g h]
  refine add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (hle.mono fun a ha ↦ EReal.toENNReal_le_toENNReal ha)))
    (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (hle.mono fun a ha ↦
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr ha)))))

/-- Almost-everywhere measurability of `(x, y) ↦ c (x, y, ζ (x, y))` when `γ (X ×ˢ Y)ᶜ = 0` and
`c` is lower semicontinuous on `(X ×ˢ Y) ×ˢ Set.univ` with closed `X, Y`. -/
lemma aemeasurable_cost_comp_of_lscOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X Y : Set E}
    (hX : IsClosed X) (hY : IsClosed Y) {c : E × E × E → EReal}
    (hc_lsc : LowerSemicontinuousOn (fun q : (E × E) × E ↦ c (q.1.1, q.1.2, q.2))
      ((X ×ˢ Y) ×ˢ Set.univ))
    {γ : Measure (E × E)} (hγ_supp : γ (X ×ˢ Y)ᶜ = 0) {ζ : E × E → E} (hζ : Measurable ζ) :
    AEMeasurable (fun p : E × E ↦ c (p.1, p.2, ζ p)) γ := by
  classical
  let S : Set ((E × E) × E) := (X ×ˢ Y) ×ˢ Set.univ
  let g : (E × E) × E → EReal := fun q ↦ if q ∈ S then c (q.1.1, q.1.2, q.2) else 0
  have hS_closed : IsClosed S := (hX.prod hY).prod isClosed_univ
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hg_meas : Measurable g := by
    refine measurable_of_Ioi fun r ↦ ?_
    have hpre_split : g ⁻¹' Set.Ioi r =
        {q ∈ S | r < c (q.1.1, q.1.2, q.2)} ∪ {q ∈ Sᶜ | r < (0 : EReal)} := by
      ext q; by_cases hq : q ∈ S <;> simp [g, hq]
    have h_lsc_meas : MeasurableSet {q ∈ S | r < c (q.1.1, q.1.2, q.2)} := by
      have hex : ∀ q ∈ {q ∈ S | r < c (q.1.1, q.1.2, q.2)},
          ∃ U : Set ((E × E) × E), IsOpen U ∧ q ∈ U ∧
            U ∩ S ⊆ {p | r < c (p.1.1, p.1.2, p.2)} := fun q hq ↦
        mem_nhdsWithin.mp (hc_lsc q hq.1 r hq.2)
      let U : Set ((E × E) × E) :=
        ⋃ q : {q // q ∈ {q ∈ S | r < c (q.1.1, q.1.2, q.2)}}, (hex q.1 q.2).choose
      have hU_open : IsOpen U := isOpen_iUnion fun q ↦ (hex q.1 q.2).choose_spec.1
      have h_eq : {q ∈ S | r < c (q.1.1, q.1.2, q.2)} = S ∩ U := by
        ext q
        refine ⟨fun hq ↦ ⟨hq.1, mem_iUnion.mpr ⟨⟨q, hq⟩, (hex q hq).choose_spec.2.1⟩⟩, ?_⟩
        rintro ⟨hqS, hqU⟩
        obtain ⟨q₀, hq₀⟩ := mem_iUnion.mp hqU
        exact ⟨hqS, (hex q₀.1 q₀.2).choose_spec.2.2 ⟨hq₀, hqS⟩⟩
      rw [h_eq]; exact hS_meas.inter hU_open.measurableSet
    have h_compl_meas : MeasurableSet {q ∈ Sᶜ | r < (0 : EReal)} := by
      by_cases hr0 : r < (0 : EReal)
      · have heq : {q ∈ Sᶜ | r < (0 : EReal)} = Sᶜ := by ext q; simp [hr0]
        rw [heq]; exact hS_meas.compl
      · have heq : {q ∈ Sᶜ | r < (0 : EReal)} = ∅ := by ext q; simp [hr0]
        rw [heq]; exact MeasurableSet.empty
    rw [hpre_split]; exact h_lsc_meas.union h_compl_meas
  have hcomp_meas : Measurable (fun p : E × E ↦ g (p, ζ p)) :=
    hg_meas.comp (measurable_id.prodMk hζ)
  refine hcomp_meas.aemeasurable.congr ?_
  filter_upwards [ae_iff.mpr hγ_supp] with p hp
  have hpS : (p, ζ p) ∈ S := ⟨hp, mem_univ _⟩
  simp [g, hpS]

lemma eq_top_of_forall_coe_le {x : EReal} (h : ∀ R : ℝ, (R : EReal) ≤ x) : x = ⊤ := by
  induction x using EReal.rec with
  | bot => exact absurd (h 0) (by simp)
  | coe r => exact absurd (EReal.coe_le_coe_iff.mp (h (r + 1))) (by linarith)
  | top => rfl

end Helpers

/-! ### Perspective integrand and bi-martingale cost functional -/

section PerspectiveCost

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positively $1$-homogeneous perspective function $g(x, y; t, w)$ associated with `c`
associated with the three-point cost. -/
noncomputable def perspectiveCost (c : E × E × E → EReal) (x y : E) (t : ℝ) (w : E) : EReal :=
  let := Classical.propDecidable
  if 0 < t then c (x, y, t⁻¹ • w) * (t : EReal)
  else if t = 0 ∧ w = 0 then 0
  else ⊤

/-- Definitional unfolding of `perspectiveCost`. -/
lemma perspectiveCost_def (c : E × E × E → EReal) (x y : E) (t : ℝ) (w : E) :
    perspectiveCost c x y t w =
      let := Classical.propDecidable
      if 0 < t then c (x, y, t⁻¹ • w) * (t : EReal)
      else if t = 0 ∧ w = 0 then 0
      else ⊤ := by
  unfold perspectiveCost; rfl

private lemma ereal_mul_pos_assoc (z : EReal) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    z * ((a * t : ℝ) : EReal) = (a : EReal) * (z * (t : EReal)) := by
  induction z using EReal.rec with
  | bot =>
    rw [EReal.bot_mul_coe_of_pos (mul_pos ha ht), EReal.bot_mul_coe_of_pos ht,
      EReal.coe_mul_bot_of_pos ha]
  | top =>
    rw [EReal.top_mul_coe_of_pos (mul_pos ha ht), EReal.top_mul_coe_of_pos ht,
      EReal.coe_mul_top_of_pos ha]
  | coe r =>
    simp only [← EReal.coe_mul]
    congr 1; ring

/-- Positive $1$-homogeneity of `perspectiveCost` in `(t, w)`. -/
lemma perspectiveCost_pos_smul {c : E × E × E → EReal} (x y : E)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (w : E) :
    perspectiveCost c x y (a * t) (a • w) = (a : EReal) * perspectiveCost c x y t w := by
  classical
  by_cases ht : 0 < t
  · have hat : 0 < a * t := mul_pos ha ht
    have hsm : (a * t)⁻¹ • (a • w) = t⁻¹ • w := by
      rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
    simp only [perspectiveCost_def, hat, ht, ↓reduceIte, hsm]
    exact ereal_mul_pos_assoc _ ha ht
  · have hat_not : ¬ 0 < a * t := fun h ↦ ht (pos_of_mul_pos_right h ha.le)
    simp only [perspectiveCost_def, hat_not, ht, ↓reduceIte]
    by_cases htw : t = 0 ∧ w = 0
    · obtain ⟨rfl, rfl⟩ := htw
      simp [mul_zero, smul_zero]
    · have hatw : ¬ (a * t = 0 ∧ a • w = 0) := fun ⟨h1, h2⟩ ↦ htw
        ⟨(mul_eq_zero.mp h1).resolve_left ha.ne', (smul_eq_zero.mp h2).resolve_left ha.ne'⟩
      simp only [hatw, htw, ↓reduceIte, EReal.coe_mul_top_of_pos ha]

/-- Convexity of `perspectiveCost c x y` in `(t, w)` under `(H1)` and `(H2)`. -/
lemma perspectiveCost_convex {X Y : Set E} {c : E × E × E → EReal}
    (_hc1 : HasCostH1 X Y c) (hc2 : HasCostH2 X Y c) {x y : E} (hx : x ∈ X) (hy : y ∈ Y) :
    Convex ℝ {p : (ℝ × E) × ℝ | perspectiveCost c x y p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  classical
  rintro ⟨⟨t₁, w₁⟩, r₁⟩ hr₁ ⟨⟨t₂, w₂⟩, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add, zero_smul] at hr₂ ⊢
    have hb1 : b = 1 := by linarith
    simpa [hb1] using hr₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_mul, add_zero, zero_smul] at hr₁ ⊢
    have ha1 : a = 1 := by linarith
    simpa [ha1] using hr₁
  have hne1 : perspectiveCost c x y t₁ w₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hr₁
  have hne2 : perspectiveCost c x y t₂ w₂ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hr₂
  have ht1_nn : 0 ≤ t₁ := by
    by_contra hlt
    have hlt' : t₁ < 0 := lt_of_not_ge hlt
    have : perspectiveCost c x y t₁ w₁ = ⊤ := by
      simp [perspectiveCost_def, not_lt.mpr hlt'.le, hlt'.ne]
    exact hne1 this
  have ht2_nn : 0 ≤ t₂ := by
    by_contra hlt
    have hlt' : t₂ < 0 := lt_of_not_ge hlt
    have : perspectiveCost c x y t₂ w₂ = ⊤ := by
      simp [perspectiveCost_def, not_lt.mpr hlt'.le, hlt'.ne]
    exact hne2 this
  have hmul_iff : ∀ {z : EReal} {t r : ℝ}, 0 < t → z * (t : EReal) ≤ (r : EReal) →
      z ≤ ((r / t : ℝ) : EReal) := fun {z t r} ht hle ↦ by
    have h' : (t : EReal) * z ≤ (t : EReal) * ((r / t : ℝ) : EReal) := by
      rw [mul_comm (t : EReal) z, ← EReal.coe_mul, mul_div_cancel₀ r ht.ne']
      exact hle
    exact (EReal.coe_mul_le_coe_mul_iff ht z ((r / t : ℝ) : EReal)).mp h'
  rcases eq_or_lt_of_le ht1_nn with rfl | ht1_pos <;>
    rcases eq_or_lt_of_le ht2_nn with rfl | ht2_pos
  · have hw1 : w₁ = 0 := by
      by_contra hw
      have : perspectiveCost c x y 0 w₁ = ⊤ := by simp [perspectiveCost_def, hw]
      exact hne1 this
    have hw2 : w₂ = 0 := by
      by_contra hw
      have : perspectiveCost c x y 0 w₂ = ⊤ := by simp [perspectiveCost_def, hw]
      exact hne2 this
    subst hw1 hw2
    have hr1' : (0 : ℝ) ≤ r₁ := EReal.coe_le_coe_iff.mp (by simpa [perspectiveCost_def] using hr₁)
    have hr2' : (0 : ℝ) ≤ r₂ := EReal.coe_le_coe_iff.mp (by simpa [perspectiveCost_def] using hr₂)
    have hsum0 : a * (0 : ℝ) + b * 0 = 0 := by ring
    have hsm0 : a • (0 : E) + b • 0 = 0 := by simp
    rw [hsum0, hsm0, perspectiveCost_def]
    simp only [lt_irrefl, ↓reduceIte, and_self, EReal.coe_nonneg]
    nlinarith
  · have hw1 : w₁ = 0 := by
      by_contra hw
      have : perspectiveCost c x y 0 w₁ = ⊤ := by simp [perspectiveCost_def, hw]
      exact hne1 this
    subst hw1
    have hr1' : 0 ≤ r₁ := EReal.coe_le_coe_iff.mp (by simpa [perspectiveCost_def] using hr₁)
    have hbt_pos : 0 < a * 0 + b * t₂ := by positivity
    simp only [perspectiveCost_def, ht2_pos, hbt_pos, ↓reduceIte] at hr₂ ⊢
    have hbt_eq : a * 0 + b * t₂ = b * t₂ := by ring
    have hsm0 : a • (0 : E) + b • w₂ = b • w₂ := by simp
    have hsm : (a * 0 + b * t₂)⁻¹ • (a • (0 : E) + b • w₂) = t₂⁻¹ • w₂ := by
      rw [hbt_eq, hsm0, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hb_pos.ne', mul_one]
    rw [hsm, hbt_eq, ereal_mul_pos_assoc _ hb_pos ht2_pos]
    have hmul : (b : EReal) * (c (x, y, t₂⁻¹ • w₂) * (t₂ : EReal)) ≤ (b : EReal) * (r₂ : EReal) :=
      (EReal.coe_mul_le_coe_mul_iff hb_pos _ _).mpr hr₂
    exact hmul.trans (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith)
  · have hw2 : w₂ = 0 := by
      by_contra hw
      have : perspectiveCost c x y 0 w₂ = ⊤ := by simp [perspectiveCost_def, hw]
      exact hne2 this
    subst hw2
    have hr2' : 0 ≤ r₂ := EReal.coe_le_coe_iff.mp (by simpa [perspectiveCost_def] using hr₂)
    have hat_pos : 0 < a * t₁ + b * 0 := by positivity
    simp only [perspectiveCost_def, ht1_pos, hat_pos, ↓reduceIte] at hr₁ ⊢
    have hat_eq : a * t₁ + b * 0 = a * t₁ := by ring
    have hsm0 : a • w₁ + b • (0 : E) = a • w₁ := by simp
    have hsm : (a * t₁ + b * 0)⁻¹ • (a • w₁ + b • (0 : E)) = t₁⁻¹ • w₁ := by
      rw [hat_eq, hsm0, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha_pos.ne', mul_one]
    rw [hsm, hat_eq, ereal_mul_pos_assoc _ ha_pos ht1_pos]
    have hmul : (a : EReal) * (c (x, y, t₁⁻¹ • w₁) * (t₁ : EReal)) ≤ (a : EReal) * (r₁ : EReal) :=
      (EReal.coe_mul_le_coe_mul_iff ha_pos _ _).mpr hr₁
    exact hmul.trans (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith)
  · simp only [perspectiveCost_def, ht1_pos, ↓reduceIte] at hr₁
    simp only [perspectiveCost_def, ht2_pos, ↓reduceIte] at hr₂
    have ht_pos : 0 < a * t₁ + b * t₂ := by positivity
    simp only [perspectiveCost_def, ht_pos, ↓reduceIte]
    have h1 : c (x, y, t₁⁻¹ • w₁) ≤ ((r₁ / t₁ : ℝ) : EReal) := hmul_iff ht1_pos hr₁
    have h2 : c (x, y, t₂⁻¹ • w₂) ≤ ((r₂ / t₂ : ℝ) : EReal) := hmul_iff ht2_pos hr₂
    let l₁ : ℝ := a * t₁ / (a * t₁ + b * t₂)
    let l₂ : ℝ := b * t₂ / (a * t₁ + b * t₂)
    have hl1_nn : 0 ≤ l₁ := by positivity
    have hl2_nn : 0 ≤ l₂ := by positivity
    have hl12 : l₁ + l₂ = 1 := by dsimp only [l₁, l₂]; field_simp [ht_pos.ne']
    rw [hasCostH2_def] at hc2
    have h1' : (t₁⁻¹ • w₁, r₁ / t₁) ∈ {p : E × ℝ | c (x, y, p.1) ≤ (p.2 : EReal)} := h1
    have h2' : (t₂⁻¹ • w₂, r₂ / t₂) ∈ {p : E × ℝ | c (x, y, p.1) ≤ (p.2 : EReal)} := h2
    have hcv := hc2 x hx y hy h1' h2' hl1_nn hl2_nn hl12
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hcv
    have hpt : l₁ • (t₁⁻¹ • w₁) + l₂ • (t₂⁻¹ • w₂) = (a * t₁ + b * t₂)⁻¹ • (a • w₁ + b • w₂) := by
      rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      congr 1 <;> congr 1
      · dsimp only [l₁]; field_simp [ht1_pos.ne', ht_pos.ne']
      · dsimp only [l₂]; field_simp [ht2_pos.ne', ht_pos.ne']
    have hval : l₁ * (r₁ / t₁) + l₂ * (r₂ / t₂) = (a * r₁ + b * r₂) / (a * t₁ + b * t₂) := by
      dsimp only [l₁, l₂]; field_simp [ht1_pos.ne', ht2_pos.ne', ht_pos.ne']
    rw [hpt, hval] at hcv
    calc c (x, y, (a * t₁ + b * t₂)⁻¹ • (a • w₁ + b • w₂)) * ((a * t₁ + b * t₂ : ℝ) : EReal)
        ≤ (((a * r₁ + b * r₂) / (a * t₁ + b * t₂) : ℝ) : EReal) *
            ((a * t₁ + b * t₂ : ℝ) : EReal) := by
          rw [mul_comm _ ((a * t₁ + b * t₂ : ℝ) : EReal),
            mul_comm (((a * r₁ + b * r₂) / (a * t₁ + b * t₂) : ℝ) : EReal)]
          exact (EReal.coe_mul_le_coe_mul_iff ht_pos _ _).mpr hcv
      _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by
          rw [← EReal.coe_mul, div_mul_cancel₀ _ ht_pos.ne']

end PerspectiveCost

/-! ### Bi-martingale cost functional, dual affine minorants, and boundary `⊤` cases -/

section DualMinorants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The extended-real bi-martingale cost functional on `BimartingaleMeasurePair E`
on signed and vector measure pairs: finite-part integration of `c(x, y, dq/dγ(x, y))` when `γ ≥ 0`,
`γ((X × Y)ᶜ) = 0`, and `q ≪ γ`, and `⊤` otherwise. -/
@[expose] noncomputable def m2otFunctional (X Y : Set E) (c : E × E × E → EReal)
    (p : BimartingaleMeasurePair E) : EReal :=
  let := Classical.propDecidable
  if p.gamma.toJordanDecomposition.negPart = 0 ∧
      p.gamma.toJordanDecomposition.posPart (X ×ˢ Y)ᶜ = 0 ∧
      p.q ≪ᵥ p.gamma.toJordanDecomposition.posPart.toENNRealVectorMeasure then
    erealIntegral p.gamma.toJordanDecomposition.posPart
      (fun z : E × E ↦ c (z.1, z.2, vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart z))
  else
    ⊤

omit [BorelSpace E] in
/-- Definitional unfolding of `m2otFunctional`. -/
lemma m2otFunctional_def (X Y : Set E) (c : E × E × E → EReal)
    (p : BimartingaleMeasurePair E) :
    m2otFunctional X Y c p =
      let := Classical.propDecidable
      if p.gamma.toJordanDecomposition.negPart = 0 ∧
          p.gamma.toJordanDecomposition.posPart (X ×ˢ Y)ᶜ = 0 ∧
          p.q ≪ᵥ p.gamma.toJordanDecomposition.posPart.toENNRealVectorMeasure then
        erealIntegral p.gamma.toJordanDecomposition.posPart
          (fun z : E × E ↦ c (z.1, z.2, vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart z))
      else
        ⊤ := by
  unfold m2otFunctional; rfl

omit [BorelSpace E] in
/-- Evaluation of `m2otFunctional` on a finite nonnegative measure `γ` supported on `X ×ˢ Y` and
an absolutely continuous vector measure `q`. -/
lemma m2otFunctional_eq_erealIntegral {X Y : Set E} {c : E × E × E → EReal}
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ_supp : γ (X ×ˢ Y)ᶜ = 0)
    {q : VectorMeasure (E × E) E} (hqγ : q ≪ᵥ γ.toENNRealVectorMeasure) :
    m2otFunctional X Y c ⟨γ.toSignedMeasure, q⟩ =
      erealIntegral γ (fun z : E × E ↦ c (z.1, z.2, vecRnDeriv q γ z)) := by
  classical
  have hneg := toSignedMeasure_toJordanDecomposition_negPart γ
  have hpos := toSignedMeasure_toJordanDecomposition_posPart γ
  simp only [m2otFunctional, hneg, hpos, hγ_supp, hqγ, and_self, ↓reduceIte]

omit [BorelSpace E] in
/-- Evaluation of `m2otFunctional` on `(γ, γ.withDensityᵥ ζ)` for an integrable vector map `ζ`. -/
lemma m2otFunctional_withDensityᵥ {X Y : Set E} {c : E × E × E → EReal}
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ_supp : γ (X ×ˢ Y)ᶜ = 0)
    {ζ : E × E → E} (hζ : Integrable ζ γ) :
    m2otFunctional X Y c ⟨γ.toSignedMeasure, γ.withDensityᵥ ζ⟩ =
      erealIntegral γ (fun z : E × E ↦ c (z.1, z.2, ζ z)) := by
  rw [m2otFunctional_eq_erealIntegral hγ_supp (withDensityᵥ_absolutelyContinuous_toENNReal γ ζ)]
  refine erealIntegral_congr_ae ?_
  filter_upwards [ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ rfl] with z hz
  rw [hz]

/-- Admissible bounded continuous affine minorants `φ(x, y) + ⟪Φ(x, y), z⟫ ≤ c(x, y, z)` on
`(X ×ˢ Y) ×ˢ univ`. -/
abbrev AdmissibleAffineBCF (X Y : Set E) (c : E × E × E → EReal) : Type _ :=
  { a : ((E × E) →ᵇ ℝ) × ((E × E) →ᵇ E) //
    ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, ((a.1 (x, y) + ⟪a.2 (x, y), z⟫ : ℝ) : EReal) ≤ c (x, y, z) }

/-- Fenchel dual supremum of bounded continuous affine minorants tested against `(γ, q)`. -/
@[expose] noncomputable def affineDualSup (X Y : Set E) (c : E × E × E → EReal)
    (p : BimartingaleMeasurePair E) : EReal :=
  ⨆ a : AdmissibleAffineBCF X Y c,
    ((weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 : ℝ) : EReal)

/-- Definitional unfolding of `affineDualSup`. -/
lemma affineDualSup_def (X Y : Set E) (c : E × E × E → EReal)
    (p : BimartingaleMeasurePair E) :
    affineDualSup X Y c p =
      ⨆ a : AdmissibleAffineBCF X Y c,
        ((weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 : ℝ) : EReal) := by
  unfold affineDualSup; rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Global affine lower bound `⟪u, z⟫ - C_u ≤ h z` extracted from superlinearity. -/
private lemma exists_inner_sub_le_of_superlinearReal {h : E → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_sup : IsSuperlinearReal h) (u : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, ⟪u, z⟫ - C ≤ h z := by
  obtain ⟨C₁, hC₁, hbd⟩ :=
    isSuperlinearReal_exists_norm_le hh_conv hh_sup (inv_pos.mpr (add_pos_of_nonneg_of_pos
      (norm_nonneg u) zero_lt_one))
  refine ⟨C₁, hC₁, fun z ↦ ?_⟩
  have h1 := hbd z
  have hpos : 0 ≤ h z + C₁ := by
    have : 0 ≤ (‖u‖ + 1)⁻¹ * (h z + C₁) := (norm_nonneg z).trans h1
    nlinarith [show (0 : ℝ) < ‖u‖ + 1 by positivity,
      mul_inv_cancel₀ (show ‖u‖ + 1 ≠ 0 by positivity)]
  have hratio : ‖u‖ / (‖u‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : ‖u‖ * ‖z‖ ≤ h z + C₁ := by
    calc ‖u‖ * ‖z‖ ≤ ‖u‖ * ((‖u‖ + 1)⁻¹ * (h z + C₁)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
      _ = (‖u‖ / (‖u‖ + 1)) * (h z + C₁) := by ring
      _ ≤ 1 * (h z + C₁) := mul_le_mul_of_nonneg_right hratio hpos
      _ = h z + C₁ := one_mul _
  linarith [le_trans (le_abs_self ⟪u, z⟫) (abs_real_inner_le_norm u z)]

/-- When `p.gamma.negPart ≠ 0`, `affineDualSup X Y c p = ⊤`. -/
lemma affineDualSup_eq_top_of_negPart_ne_zero {X Y : Set E} {c : E × E × E → EReal}
    {C₀ : ℝ} (hC₀ : ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C₀ : EReal) ≤ c (x, y, z))
    {p : BimartingaleMeasurePair E} (hneg : p.gamma.toJordanDecomposition.negPart ≠ 0) :
    affineDualSup X Y c p = ⊤ := by
  have hex : ∃ φ : (E × E) →ᵇ ℝ, (∀ z, 0 ≤ φ z) ∧
      ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p.gamma] < 0 := by
    by_contra hall
    push Not at hall
    exact hneg (signedMeasure_eq_posPart_of_nonneg_bcf_integral p.gamma hall).1
  obtain ⟨φ, hφ_nn, hφ_neg⟩ := hex
  refine eq_top_of_forall_coe_le fun R ↦ ?_
  let val0 : ℝ := weakEvalScalar p.gamma (BoundedContinuousFunction.const (E × E) C₀)
  let negRate : ℝ := -∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p.gamma]
  have hrate_pos : 0 < negRate := neg_pos.mpr hφ_neg
  let t : ℝ := max 0 ((R + 1 - val0) / negRate)
  have ht_nn : 0 ≤ t := le_max_left _ _
  let ψ : (E × E) →ᵇ ℝ := BoundedContinuousFunction.const (E × E) C₀ - t • φ
  let a : AdmissibleAffineBCF X Y c := ⟨(ψ, 0), fun x hx y hy z ↦ by
    have hψ_le : ψ (x, y) ≤ C₀ := by
      simp only [ψ, FunLike.coe_sub, FunLike.coe_smul,
        BoundedContinuousFunction.const_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht_nn (hφ_nn (x, y))]
    have h0 : (0 : (E × E) →ᵇ E) (x, y) = 0 := rfl
    rw [h0, inner_zero_left, add_zero]
    exact (EReal.coe_le_coe_iff.mpr hψ_le).trans (hC₀ x hx y hy z)⟩
  have hval : ((R : ℝ) : EReal) ≤
      ((weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hq0 : weakEvalVec p.q a.1.2 = 0 := map_zero (weakEvalVec p.q)
    have hsc : weakEvalScalar p.gamma a.1.1 = val0 + t * negRate := by
      change weakEvalScalar p.gamma (BoundedContinuousFunction.const (E × E) C₀ - t • φ) = _
      rw [map_sub, map_smul, smul_eq_mul, weakEvalScalar_apply p.gamma φ]
      dsimp only [val0, negRate]; ring
    rw [hq0, add_zero, hsc]
    have ht_ge : (R + 1 - val0) / negRate ≤ t := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right ht_ge hrate_pos.le,
      div_mul_cancel₀ (R + 1 - val0) hrate_pos.ne']
  exact hval.trans (le_iSup (fun b : AdmissibleAffineBCF X Y c ↦
    ((weakEvalScalar p.gamma b.1.1 + weakEvalVec p.q b.1.2 : ℝ) : EReal)) a)

/-- When `p.gamma` is nonnegative (`negPart = 0`) and `posPart (X ×ˢ Y)ᶜ ≠ 0`,
`affineDualSup X Y c p = ⊤`. -/
lemma affineDualSup_eq_top_of_posPart_compl_ne_zero {X Y : Set E}
    (hX : IsClosed X) (hY : IsClosed Y) {c : E × E × E → EReal}
    {C₀ : ℝ} (hC₀ : ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C₀ : EReal) ≤ c (x, y, z))
    {p : BimartingaleMeasurePair E} (hneg : p.gamma.toJordanDecomposition.negPart = 0)
    (hcompl : p.gamma.toJordanDecomposition.posPart (X ×ˢ Y)ᶜ ≠ 0) :
    affineDualSup X Y c p = ⊤ := by
  let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
  have hγ_fin : IsFiniteMeasure γ := inferInstance
  have hp_eq : p.gamma = γ.toSignedMeasure := eq_posPart_toSignedMeasure_of_negPart_eq_zero hneg
  have hXY_closed : IsClosed (X ×ˢ Y) := hX.prod hY
  have hU_meas : MeasurableSet (X ×ˢ Y)ᶜ := hXY_closed.isOpen_compl.measurableSet
  have hγU_pos : 0 < γ (X ×ˢ Y)ᶜ := pos_iff_ne_zero.mpr hcompl
  let ε : ℝ≥0∞ := γ (X ×ˢ Y)ᶜ / 2
  have hε0 : ε ≠ 0 := by
    simp only [ε, ne_eq, ENNReal.div_eq_zero_iff, hγU_pos.ne', ENNReal.ofNat_ne_top, or_self,
      not_false_eq_true]
  obtain ⟨K, hKU, _, hK_cl, hγK⟩ :=
    hU_meas.exists_isCompact_isClosed_lt_add (measure_ne_top γ _) hε0
  have hK_pos : 0 < γ.real K := by
    have hK_ne : γ K ≠ 0 := by
      intro hk0
      rw [hk0, zero_add] at hγK
      have hle : γ (X ×ˢ Y)ᶜ / 2 ≤ γ (X ×ˢ Y)ᶜ := ENNReal.half_le_self
      exact lt_irrefl _ (hγK.trans_le hle)
    exact ENNReal.toReal_pos hK_ne (measure_ne_top γ K)
  have hdisj : Disjoint (X ×ˢ Y) K := Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hKU hz2 hz1
  obtain ⟨f, hfXY, hfK, hf01⟩ := exists_continuous_zero_one_of_isClosed hXY_closed hK_cl hdisj
  let φ : (E × E) →ᵇ ℝ :=
    { toFun := f
      continuous_toFun := f.continuous
      map_bounded' := ⟨1, fun z₁ z₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [(hf01 z₁).1, (hf01 z₁).2, (hf01 z₂).1, (hf01 z₂).2]⟩ }
  have hint_pos : 0 < ∫ z, φ z ∂γ := by
    have hind : γ.real K ≤ ∫ z, φ z ∂γ := by
      have hmono : ∫ z, K.indicator (fun _ ↦ (1 : ℝ)) z ∂γ ≤ ∫ z, φ z ∂γ :=
        integral_mono (IntegrableOn.integrable_indicator
          (integrableOn_const (hs := measure_ne_top γ K)) hK_cl.measurableSet) (φ.integrable γ)
          fun z ↦ by
            by_cases hz : z ∈ K
            · rw [Set.indicator_of_mem hz]
              change 1 ≤ f z
              rw [hfK hz, Pi.one_apply]
            · rw [Set.indicator_of_notMem hz]
              change 0 ≤ f z
              exact (hf01 z).1
      simpa [integral_indicator hK_cl.measurableSet, setIntegral_const, smul_eq_mul] using hmono
    exact hK_pos.trans_le hind
  refine eq_top_of_forall_coe_le fun R ↦ ?_
  let val0 : ℝ := C₀ * γ.real Set.univ
  let t : ℝ := max 0 ((R + 1 - val0) / ∫ z, φ z ∂γ)
  let ψ : (E × E) →ᵇ ℝ := BoundedContinuousFunction.const (E × E) C₀ + t • φ
  let a : AdmissibleAffineBCF X Y c := ⟨(ψ, 0), fun x hx y hy z ↦ by
    have hf0 : f (x, y) = 0 := hfXY ⟨hx, hy⟩
    have hψ_eq : ψ (x, y) = C₀ := by
      simp [ψ, BoundedContinuousFunction.const_apply, hf0, φ]
    have h0 : (0 : (E × E) →ᵇ E) (x, y) = 0 := rfl
    rw [h0, inner_zero_left, add_zero, hψ_eq]
    exact hC₀ x hx y hy z⟩
  have hval : ((R : ℝ) : EReal) ≤
      ((weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hq0 : weakEvalVec p.q a.1.2 = 0 := map_zero (weakEvalVec p.q)
    have hsc : weakEvalScalar p.gamma a.1.1 = val0 + t * ∫ z, φ z ∂γ := by
      rw [weakEvalScalar_apply, hp_eq, VectorMeasure.integral_mul_toSignedMeasure]
      change ∫ z, (C₀ + t * φ z) ∂γ = val0 + t * ∫ z, φ z ∂γ
      rw [integral_add (integrable_const C₀) ((φ.integrable γ).const_mul t),
        integral_const, smul_eq_mul, mul_comm (γ.real Set.univ) C₀, integral_const_mul]
    rw [hq0, add_zero, hsc]
    have ht_ge : (R + 1 - val0) / ∫ z, φ z ∂γ ≤ t := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right ht_ge hint_pos.le,
      div_mul_cancel₀ (R + 1 - val0) hint_pos.ne']
  exact hval.trans (le_iSup (fun b : AdmissibleAffineBCF X Y c ↦
    ((weakEvalScalar p.gamma b.1.1 + weakEvalVec p.q b.1.2 : ℝ) : EReal)) a)

/-- When `p.gamma = γ.toSignedMeasure` and `¬ (p.q ≪ᵥ γ)`, `affineDualSup X Y c p = ⊤`. -/
lemma affineDualSup_eq_top_of_not_ac {X Y : Set E} {c : E × E × E → EReal}
    (hc3 : HasCostH3 X Y c) {p : BimartingaleMeasurePair E}
    (hneg : p.gamma.toJordanDecomposition.negPart = 0)
    (hnac : ¬ p.q ≪ᵥ p.gamma.toJordanDecomposition.posPart.toENNRealVectorMeasure) :
    affineDualSup X Y c p = ⊤ := by
  let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
  have hγ_fin : IsFiniteMeasure γ := inferInstance
  have hp_eq : p.gamma = γ.toSignedMeasure := eq_posPart_toSignedMeasure_of_negPart_eq_zero hneg
  rw [hasCostH3_def] at hc3
  obtain ⟨h, hh_conv, hh_sup, hhc⟩ := hc3
  have hcoord_ex : ∃ i : Fin (Module.finrank ℝ E),
      ¬ vecCoordSignedMeasure p.q i ≪ᵥ γ.toENNRealVectorMeasure := by
    by_contra hall
    push Not at hall
    apply hnac
    intro B hγB
    rw [vecMeasure_apply_eq_sum p.q B]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hall i hγB, zero_smul]
  obtain ⟨i, hi_nac⟩ := hcoord_ex
  let s : SignedMeasure (E × E) := vecCoordSignedMeasure p.q i
  have hexB : ∃ B : Set (E × E), MeasurableSet B ∧ γ B = 0 ∧ s B ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi_nac
    intro B hγB
    by_cases hBm : MeasurableSet B
    · exact hall B hBm (by simpa [Measure.toENNRealVectorMeasure_apply_measurable hBm] using hγB)
    · exact s.not_measurable hBm
  obtain ⟨B, hBm, hγB, hsB⟩ := hexB
  let σ : ℝ := if 0 < s B then 1 else -1
  let m₀ : ℝ := σ * s B
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀, σ]
    split_ifs with h0
    · simpa using h0
    · linarith [lt_of_le_of_ne (not_lt.mp h0) hsB]
  let pPos : Measure (E × E) := s.toJordanDecomposition.posPart
  let pNeg : Measure (E × E) := s.toJordanDecomposition.negPart
  let μ₁ : Measure (E × E) := pPos + pNeg
  have hpPos_fin : IsFiniteMeasure pPos := inferInstance
  have hpNeg_fin : IsFiniteMeasure pNeg := inferInstance
  have hμ₁_fin : IsFiniteMeasure μ₁ := inferInstance
  let ε₁ : ℝ≥0∞ := ENNReal.ofReal (m₀ / 4)
  have hε₁_pos : ε₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨K, hKB, _, hK_cl, hμK⟩ :=
    hBm.exists_isCompact_isClosed_lt_add (measure_ne_top μ₁ B) hε₁_pos
  have hγK : γ K = 0 := measure_mono_null hKB hγB
  have hμ₁_BK : μ₁.real (B \ K) < m₀ / 4 := by
    have hlt : μ₁ (B \ K) < ε₁ := by
      by_contra hge
      have h1 : μ₁ K + ε₁ ≤ μ₁ K + μ₁ (B \ K) := add_le_add le_rfl (not_lt.mp hge)
      rw [measure_sdiff hKB hK_cl.measurableSet.nullMeasurableSet (measure_ne_top μ₁ K),
        add_tsub_cancel_of_le (measure_mono hKB)] at h1
      exact absurd hμK (not_lt_of_ge h1)
    simpa [measureReal_def, ε₁, ENNReal.ofReal_eq_coe_nnreal] using
      (ENNReal.toReal_strict_mono (by finiteness : ε₁ ≠ ⊤) hlt).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
  have hs_diff : |s B - s K| ≤ μ₁.real (B \ K) := by
    have hp_d : pPos.real B - pPos.real K = pPos.real (B \ K) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        measure_sdiff hKB hK_cl.measurableSet.nullMeasurableSet (measure_ne_top pPos K),
        ENNReal.toReal_sub_of_le (measure_mono hKB) (measure_ne_top pPos B)]
    have hn_d : pNeg.real B - pNeg.real K = pNeg.real (B \ K) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        measure_sdiff hKB hK_cl.measurableSet.nullMeasurableSet (measure_ne_top pNeg K),
        ENNReal.toReal_sub_of_le (measure_mono hKB) (measure_ne_top pNeg B)]
    have hsB_eq : s B = pPos.real B - pNeg.real B := by
      have hdec := s.toSignedMeasure_toJordanDecomposition.symm
      have hdec' := congrArg (fun m : SignedMeasure (E × E) ↦ m B) hdec
      simpa [pPos, pNeg, JordanDecomposition.toSignedMeasure,
        Measure.toSignedMeasure_apply_measurable hBm, measureReal_def] using hdec'
    have hsK_eq : s K = pPos.real K - pNeg.real K := by
      have hdec := s.toSignedMeasure_toJordanDecomposition.symm
      have hdec' := congrArg (fun m : SignedMeasure (E × E) ↦ m K) hdec
      simpa [pPos, pNeg, JordanDecomposition.toSignedMeasure,
        Measure.toSignedMeasure_apply_measurable hK_cl.measurableSet, measureReal_def] using hdec'
    have hμ_diff : μ₁.real (B \ K) = pPos.real (B \ K) + pNeg.real (B \ K) := by
      simp [μ₁, measureReal_def, ENNReal.toReal_add (measure_ne_top pPos _) (measure_ne_top pNeg _)]
    rw [hsB_eq, hsK_eq, hμ_diff]
    have h1 : 0 ≤ pPos.real (B \ K) := measureReal_nonneg
    have h2 : 0 ≤ pNeg.real (B \ K) := measureReal_nonneg
    rw [show pPos.real B - pNeg.real B - (pPos.real K - pNeg.real K) =
      pPos.real (B \ K) - pNeg.real (B \ K) by linarith]
    rw [abs_le]; constructor <;> linarith
  have hmK : (3 * m₀ / 4) < σ * s K := by
    have h1 : σ * (s B - s K) ≤ |σ * (s B - s K)| := le_abs_self _
    have h2 : |σ * (s B - s K)| = |s B - s K| := by
      rw [abs_mul]; dsimp only [σ]; split_ifs <;> simp
    linarith [hs_diff, hμ₁_BK]
  obtain ⟨Ch, _, hCh_bd⟩ := exists_inner_sub_le_of_superlinearReal hh_conv hh_sup (0 : E)
  have hCh_le : ∀ z : E, -Ch ≤ h z := fun z ↦ by simpa using hCh_bd z
  refine eq_top_of_forall_coe_le fun R ↦ ?_
  let t : ℝ := (max R 0 + Ch * γ.real Set.univ + 2) / (m₀ / 2)
  have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
  let eᵢ : E := stdOrthonormalBasis ℝ E i
  let u : E := (t * σ) • eᵢ
  obtain ⟨Cu, _, hCu_bd⟩ := exists_inner_sub_le_of_superlinearReal hh_conv hh_sup u
  let ε_q : ℝ≥0∞ := ENNReal.ofReal (m₀ / 4)
  let ε_γ : ℝ≥0∞ := ENNReal.ofReal ((Cu + Ch + 1)⁻¹)
  have hεq_pos : ε_q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hεγ_pos : ε_γ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨V₁, hKV₁, hV₁_open, hμV₁⟩ :=
    Set.exists_isOpen_lt_add (μ := μ₁) K (measure_ne_top μ₁ K) hεq_pos
  obtain ⟨V₂, hKV₂, hV₂_open, hγV₂⟩ :=
    Set.exists_isOpen_lt_add (μ := γ) K (measure_ne_top γ K) hεγ_pos
  let V : Set (E × E) := V₁ ∩ V₂
  have hKV : K ⊆ V := Set.subset_inter hKV₁ hKV₂
  have hV_open : IsOpen V := hV₁_open.inter hV₂_open
  have hμ_VK : μ₁.real (V \ K) < m₀ / 4 := by
    have hsub : μ₁ (V \ K) ≤ μ₁ (V₁ \ K) :=
      measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)
    have hlt : μ₁ (V₁ \ K) < ε_q := by
      by_contra hge
      have h1 : μ₁ K + ε_q ≤ μ₁ K + μ₁ (V₁ \ K) := add_le_add le_rfl (not_lt.mp hge)
      rw [measure_sdiff hKV₁ hK_cl.measurableSet.nullMeasurableSet (measure_ne_top μ₁ K),
        add_tsub_cancel_of_le (measure_mono hKV₁)] at h1
      exact absurd hμV₁ (not_lt_of_ge h1)
    simpa [measureReal_def, ε_q, ENNReal.ofReal_eq_coe_nnreal] using
      (ENNReal.toReal_strict_mono (by finiteness : ε_q ≠ ⊤) (hsub.trans_lt hlt)).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
  have hγV : γ.real V < (Cu + Ch + 1)⁻¹ := by
    have hlt : γ V < ε_γ := calc γ V ≤ γ V₂ := measure_mono inter_subset_right
      _ < γ K + ε_γ := hγV₂
      _ = ε_γ := by rw [hγK, zero_add]
    simpa [measureReal_def, ε_γ, ENNReal.ofReal_eq_coe_nnreal] using
      (ENNReal.toReal_strict_mono (by finiteness : ε_γ ≠ ⊤) hlt).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨f, hfVc, hfK, hf01⟩ := exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl hK_cl
    (Set.disjoint_compl_left_iff_subset.mpr hKV)
  let φ : (E × E) →ᵇ ℝ :=
    { toFun := fun z ↦ (1 - f z) * (-Ch) + f z * (-Cu)
      continuous_toFun := ((continuous_const.sub f.continuous).mul continuous_const).add
        (f.continuous.mul continuous_const)
      map_bounded' := ⟨2 * (Ch + Cu), fun z₁ z₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        have hb (z : E × E) : |(1 - f z) * (-Ch) + f z * (-Cu)| ≤ Ch + Cu := by
          have := (hf01 z).1; have := (hf01 z).2
          rw [abs_le]; constructor <;> nlinarith
        have h1 := abs_le.mp (hb z₁); have h2 := abs_le.mp (hb z₂)
        constructor <;> linarith⟩ }
  let Φ : (E × E) →ᵇ E :=
    { toFun := fun z ↦ f z • u
      continuous_toFun := f.continuous.smul continuous_const
      map_bounded' := ⟨2 * ‖u‖, fun z₁ z₂ ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have := (hf01 z₁).1; have := (hf01 z₁).2
        have := (hf01 z₂).1; have := (hf01 z₂).2
        exact (mul_le_mul_of_nonneg_right
          (show |f z₁ - f z₂| ≤ 2 from abs_le.mpr ⟨by linarith, by linarith⟩)
          (norm_nonneg u)).trans (by linarith [norm_nonneg u])⟩ }
  let a : AdmissibleAffineBCF X Y c := ⟨(φ, Φ), fun x hx y hy z ↦ by
    have := (hf01 (x, y)).1; have := (hf01 (x, y)).2
    have hle_h : φ (x, y) + ⟪Φ (x, y), z⟫ ≤ h z := by
      simp only [φ, Φ, BoundedContinuousFunction.coe_mk, inner_smul_left, RCLike.conj_to_real]
      nlinarith [hCh_le z, hCu_bd z]
    exact (EReal.coe_le_coe_iff.mpr hle_h).trans (hhc x hx y hy z)⟩
  have hval : ((R : ℝ) : EReal) ≤
      ((weakEvalScalar p.gamma a.1.1 + weakEvalVec p.q a.1.2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hsc_bd : -Ch * γ.real Set.univ - 1 ≤ weakEvalScalar p.gamma a.1.1 := by
      rw [weakEvalScalar_apply, hp_eq, VectorMeasure.integral_mul_toSignedMeasure]
      have hpt : ∀ z, -Ch - V.indicator (fun _ ↦ Ch + Cu) z ≤ a.1.1 z := fun z ↦ by
        by_cases hz : z ∈ V
        · simp only [Set.indicator_of_mem hz, a, φ, BoundedContinuousFunction.coe_mk]
          have := (hf01 z).1; have := (hf01 z).2; nlinarith
        · have hz0 : f z = 0 := hfVc hz
          simp [Set.indicator_of_notMem hz, a, φ, hz0]
      have hint1 : Integrable (fun z ↦ -Ch - V.indicator (fun _ ↦ Ch + Cu) z) γ :=
        (integrable_const (-Ch)).sub (IntegrableOn.integrable_indicator
          (integrableOn_const (hs := measure_ne_top γ V)) hV_open.measurableSet)
      have hmono := integral_mono hint1 (a.1.1.integrable γ) hpt
      have hlow : ∫ z, (-Ch - V.indicator (fun _ ↦ Ch + Cu) z) ∂γ =
          -Ch * γ.real Set.univ - (Ch + Cu) * γ.real V := by
        rw [integral_sub (integrable_const _) (IntegrableOn.integrable_indicator
          (integrableOn_const (hs := measure_ne_top γ V)) hV_open.measurableSet),
          integral_const, smul_eq_mul, integral_indicator hV_open.measurableSet,
          setIntegral_const, smul_eq_mul]; ring
      have hsmall : (Ch + Cu) * γ.real V ≤ 1 := by
        calc (Ch + Cu) * γ.real V ≤ (Cu + Ch + 1) * (Cu + Ch + 1)⁻¹ :=
              mul_le_mul (by linarith) hγV.le measureReal_nonneg (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      linarith
    have hvec_eq : weakEvalVec p.q a.1.2 =
        (t * σ) * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg)) := by
      rw [weakEvalVec_apply]
      have hΦ_eq : (a.1.2 : (E × E) → E) = fun z ↦ (t * σ * f z) • eᵢ := funext fun z ↦ by
        change f z • ((t * σ) • eᵢ) = (t * σ * f z) • eᵢ
        rw [smul_smul]; ring_nf
      have hf_ts_int : p.q.Integrable (fun z ↦ t * σ * f z) :=
        vectorMeasure_integrable_of_bounded p.q
          (continuous_const.mul f.continuous).aestronglyMeasurable
          (fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have := (hf01 z).1; have := (hf01 z).2
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩))
      have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL p.q hf_ts_int
        (ContinuousLinearMap.toSpanSingleton ℝ eᵢ) (innerSL ℝ eᵢ) (ContinuousLinearMap.id ℝ ℝ)
        (B := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) (B' := ContinuousLinearMap.mul ℝ ℝ)
        (fun x y ↦ show ⟪x • eᵢ, y⟫ = x * ⟪eᵢ, y⟫ from real_inner_smul_left eᵢ y x)
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply] at hnat
      have hΦ_eq2 : ∫ᵛ z, (a.1.2 : (E × E) → E) z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); p.q] =
          ∫ᵛ z, (t * σ * f z) ∂[ContinuousLinearMap.mul ℝ ℝ; s] := by
        simpa [hΦ_eq, vecCoordSignedMeasure_def, s, eᵢ] using hnat
      rw [hΦ_eq2]
      have hf_int_s : s.Integrable (fun z ↦ t * σ * f z) :=
        vectorMeasure_integrable_of_bounded s
          (continuous_const.mul f.continuous).aestronglyMeasurable
          (fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have := (hf01 z).1; have := (hf01 z).2
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩))
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart s hf_int_s]
      change (∫ z, t * σ * f z ∂pPos) - (∫ z, t * σ * f z ∂pNeg) = _
      rw [integral_const_mul, integral_const_mul]; ring
    have hf_int_m : ∀ {μ : Measure (E × E)} [IsFiniteMeasure μ], Integrable f μ := fun {μ} _ ↦
      ⟨f.continuous.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; have := (hf01 z).1; have := (hf01 z).2
          exact abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    have hdiff_s : (∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg) - s K =
        (∫ z in V \ K, f z ∂pPos) - (∫ z in V \ K, f z ∂pNeg) := by
      have hV_supp : ∀ {μ : Measure (E × E)} [IsFiniteMeasure μ],
          ∫ z, f z ∂μ = μ.real K + ∫ z in V \ K, f z ∂μ := fun {μ} _ ↦ by
        have hsplit := integral_add_compl hV_open.measurableSet (hf_int_m (μ := μ))
        have hzero : ∫ z in Vᶜ, f z ∂μ = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ hfVc hz
        rw [hzero, add_zero] at hsplit
        have hsplit2 : ∫ z in V, f z ∂μ = ∫ z in K, f z ∂μ + ∫ z in V \ K, f z ∂μ := by
          rw [← setIntegral_union
            (Set.disjoint_left.mpr fun _ (h1 : _ ∈ K) (h2 : _ ∈ V \ K) ↦ h2.2 h1)
            (hV_open.measurableSet.diff hK_cl.measurableSet)
            (hf_int_m (μ := μ)).integrableOn (hf_int_m (μ := μ)).integrableOn,
            Set.union_sdiff_cancel hKV]
        have hK_eq : ∫ z in K, f z ∂μ = μ.real K := by
          rw [setIntegral_congr_fun hK_cl.measurableSet fun z hz ↦ (hfK hz).trans (Pi.one_apply z),
            setIntegral_const, smul_eq_mul, mul_one]
        linarith
      have hsK_eq : s K = pPos.real K - pNeg.real K := by
        have hdec := s.toSignedMeasure_toJordanDecomposition.symm
        have hdec' := congrArg (fun m : SignedMeasure (E × E) ↦ m K) hdec
        simpa [pPos, pNeg, JordanDecomposition.toSignedMeasure,
          Measure.toSignedMeasure_apply_measurable hK_cl.measurableSet, measureReal_def] using hdec'
      rw [hV_supp (μ := pPos), hV_supp (μ := pNeg), hsK_eq]; ring
    have hrem_bd : |(∫ z in V \ K, f z ∂pPos) - (∫ z in V \ K, f z ∂pNeg)| ≤ μ₁.real (V \ K) := by
      have hVK_m : MeasurableSet (V \ K) := hV_open.measurableSet.diff hK_cl.measurableSet
      have h1 : 0 ≤ ∫ z in V \ K, f z ∂pPos := setIntegral_nonneg hVK_m fun z _ ↦ (hf01 z).1
      have h2 : 0 ≤ ∫ z in V \ K, f z ∂pNeg := setIntegral_nonneg hVK_m fun z _ ↦ (hf01 z).1
      have h3 : ∫ z in V \ K, f z ∂pPos ≤ pPos.real (V \ K) := by
        have := setIntegral_mono_on (hf_int_m (μ := pPos)).integrableOn
          (integrableOn_const (hs := measure_ne_top pPos _)) hVK_m (fun z _ ↦ (hf01 z).2)
        simpa [setIntegral_const, smul_eq_mul] using this
      have h4 : ∫ z in V \ K, f z ∂pNeg ≤ pNeg.real (V \ K) := by
        have := setIntegral_mono_on (hf_int_m (μ := pNeg)).integrableOn
          (integrableOn_const (hs := measure_ne_top pNeg _)) hVK_m (fun z _ ↦ (hf01 z).2)
        simpa [setIntegral_const, smul_eq_mul] using this
      have hμ_diff : μ₁.real (V \ K) = pPos.real (V \ K) + pNeg.real (V \ K) := by
        simp [μ₁, measureReal_def,
          ENNReal.toReal_add (measure_ne_top pPos _) (measure_ne_top pNeg _)]
      rw [abs_le, hμ_diff]; constructor <;> linarith
    have hsig_ge : m₀ / 2 ≤ σ * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg)) := by
      have hrem_abs : |σ * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg) - s K)| ≤ m₀ / 4 := by
        rw [abs_mul, hdiff_s]
        have : |σ| = 1 := by dsimp only [σ]; split_ifs <;> simp
        rw [this, one_mul]; exact hrem_bd.trans hμ_VK.le
      have := (abs_le.mp hrem_abs).1
      linarith [show σ * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg)) =
        σ * s K + σ * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg) - s K) by ring]
    have hvec_ge : max R 0 + Ch * γ.real Set.univ + 2 ≤ weakEvalVec p.q a.1.2 := by
      rw [hvec_eq, mul_assoc]
      calc max R 0 + Ch * γ.real Set.univ + 2 = t * (m₀ / 2) := by
            dsimp only [t]; field_simp [hm₀_pos.ne']
        _ ≤ t * (σ * ((∫ z, f z ∂pPos) - (∫ z, f z ∂pNeg))) :=
            mul_le_mul_of_nonneg_left hsig_ge ht_pos.le
    linarith [le_max_left R 0]
  exact hval.trans (le_iSup (fun b : AdmissibleAffineBCF X Y c ↦
    ((weakEvalScalar p.gamma b.1.1 + weakEvalVec p.q b.1.2 : ℝ) : EReal)) a)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Countable sequence of `AdmissibleAffineBCF X Y c` whose pointwise supremum equals
`c (x, y, z)` on `(X ×ˢ Y) ×ˢ univ`. -/
lemma exists_countable_bcf_minorants {X Y : Set E} {c : E × E × E → EReal}
    (hc : IsAdmissibleCostOn X Y c) :
    ∃ b : ℕ → AdmissibleAffineBCF X Y c,
      (∃ C₀ : ℝ, (∀ p : E × E, (b 0).1.2 p = 0 ∧ (b 0).1.1 p = C₀) ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (C₀ : EReal) ≤ c (x, y, z)) ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E,
        ⨆ n : ℕ, (((b n).1.1 (x, y) + ⟪(b n).1.2 (x, y), z⟫ : ℝ) : EReal) = c (x, y, z) := by
  classical
  rw [isAdmissibleCostOn_def, hasCostH1_def, hasCostH2_def, hasCostH3_def] at hc
  rcases hc with ⟨⟨hc1_lsc, hc1_bot, C₀, hC₀⟩, hc2, ⟨h, hh_conv, hh_sup, hhc⟩⟩
  let b0 : AdmissibleAffineBCF X Y c := ⟨(BoundedContinuousFunction.const (E × E) C₀, 0),
    fun x hx y hy z ↦ by
      have h0 : (0 : (E × E) →ᵇ E) (x, y) = 0 := rfl
      rw [h0, inner_zero_left, add_zero, BoundedContinuousFunction.const_apply]
      exact hC₀ x hx y hy z⟩
  by_cases hXY_empty : (X ×ˢ Y).Nonempty
  swap
  · refine ⟨fun _ ↦ b0, ⟨C₀, fun _ ↦ ⟨rfl, rfl⟩, hC₀⟩, fun x hx y hy _ ↦ ?_⟩
    exact False.elim (hXY_empty ⟨(x, y), ⟨hx, hy⟩⟩)
  let W : Set (((E × E) × E) × ℝ) :=
    { q | q.1.1 ∈ X ×ˢ Y ∧ (q.2 : EReal) < c (q.1.1.1, q.1.1.2, q.1.2) }
  have hex_loc : ∀ q ∈ W, ∃ (U : Set (E × E)) (s' : ℝ) (v : E),
      IsOpen U ∧ q.1.1 ∈ U ∧ q.2 < s' + ⟪v, q.1.2⟫ ∧
        ∀ x ∈ X, ∀ y ∈ Y, ∀ z : E, (x, y) ∈ U →
          ((s' + ⟪v, z⟫ : ℝ) : EReal) ≤ c (x, y, z) := by
    rintro ⟨⟨⟨x₀, y₀⟩, z₀⟩, t⟩ ⟨⟨hx₀, hy₀⟩, ht⟩
    dsimp only at ht ⊢
    obtain ⟨t', ht', ht'_lt⟩ : ∃ t' : ℝ, t < t' ∧ (t' : EReal) < c (x₀, y₀, z₀) := by
      induction hfx : c (x₀, y₀, z₀) using EReal.rec with
      | bot => exact absurd (hfx ▸ hC₀ x₀ hx₀ y₀ hy₀ z₀) (not_le.mpr (EReal.bot_lt_coe C₀))
      | top => exact ⟨t + 1, lt_add_one t, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hfx, EReal.coe_lt_coe_iff] at ht
        exact ⟨(t + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hz_lsc : LowerSemicontinuous fun z : E ↦ c (x₀, y₀, z) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hmem := mem_nhdsWithin.mp (hc1_lsc ((x₀, y₀), z) ⟨⟨hx₀, hy₀⟩, mem_univ _⟩ y hz)
      rcases hmem with ⟨O, hO_open, hOz, hOsub⟩
      have hpre_open : IsOpen ((fun w : E ↦ ((x₀, y₀), w)) ⁻¹' O) :=
        hO_open.preimage (continuous_const.prodMk continuous_id)
      refine Filter.mem_of_superset (hpre_open.mem_nhds hOz) fun w hw ↦ ?_
      exact hOsub ⟨hw, ⟨⟨hx₀, hy₀⟩, mem_univ _⟩⟩
    obtain ⟨ℓ, s₀, hle₀, heq₀⟩ :=
      TauCeti.exists_affine_le_of_lt (hc2 x₀ hx₀ y₀ hy₀) hz_lsc (fun z ↦ hc1_bot (x₀, y₀, z)) ht'_lt
    let v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv_eq : ∀ z : E, ⟪v, z⟫ = ℓ z := fun z ↦ InnerProductSpace.toDual_symm_apply
    let δ : ℝ := (t' - t) / 2
    have hδ : 0 < δ := div_pos (sub_pos.mpr ht') zero_lt_two
    let s' : ℝ := s₀ - δ
    have hts' : t < s' + ⟪v, z₀⟫ := by rw [hv_eq]; dsimp only [s', δ]; linarith
    rw [isSuperlinearReal_def] at hh_sup
    obtain ⟨R₁, _, htail⟩ := hh_sup (‖v‖ + 1)
    let R : ℝ := max R₁ (|s'| + 1)
    have hex_z : ∀ z ∈ Metric.closedBall (0 : E) R,
        ∃ (Uz : Set (E × E)) (Wz : Set E), IsOpen Uz ∧ IsOpen Wz ∧
          (x₀, y₀) ∈ Uz ∧ z ∈ Wz ∧
          ∀ x ∈ X, ∀ y ∈ Y, ∀ w : E, (x, y) ∈ Uz → w ∈ Wz →
            ((s' + ⟪v, w⟫ : ℝ) : EReal) ≤ c (x, y, w) := fun z _ ↦ by
      let m : ℝ := s' + ⟪v, z⟫ + δ / 2
      have hm_lt : (m : EReal) < c (x₀, y₀, z) := by
        have h1 : m < ℓ z + s₀ := by rw [← hv_eq]; dsimp only [m, s']; linarith
        exact (EReal.coe_lt_coe_iff.mpr h1).trans_le (hle₀ z)
      obtain ⟨O, hO_open, hOz, hOsub⟩ :=
        mem_nhdsWithin.mp (hc1_lsc ((x₀, y₀), z) ⟨⟨hx₀, hy₀⟩, mem_univ _⟩ m hm_lt)
      obtain ⟨Uz, Wz₁, hUz_open, hWz1_open, hx₀Uz, hzWz1, hprod⟩ :=
        isOpen_prod_iff.mp hO_open (x₀, y₀) z hOz
      let Wz₂ : Set E := { w : E | s' + ⟪v, w⟫ < m }
      have hWz2_open : IsOpen Wz₂ :=
        isOpen_lt (continuous_const.add (continuous_const.inner continuous_id)) continuous_const
      have hzWz2 : z ∈ Wz₂ := by change s' + ⟪v, z⟫ < s' + ⟪v, z⟫ + δ / 2; linarith
      refine ⟨Uz, Wz₁ ∩ Wz₂, hUz_open, hWz1_open.inter hWz2_open, hx₀Uz, ⟨hzWz1, hzWz2⟩, ?_⟩
      intro x hx y hy w hxw hww
      have hwm : (s' + ⟪v, w⟫ : EReal) ≤ (m : EReal) := EReal.coe_le_coe_iff.mpr hww.2.le
      have hmem_O : ((x, y), w) ∈ O := hprod ⟨hxw, hww.1⟩
      have hmem_S : ((x, y), w) ∈ (X ×ˢ Y) ×ˢ Set.univ := ⟨⟨hx, hy⟩, mem_univ w⟩
      have hmc : (m : EReal) < c (x, y, w) := hOsub ⟨hmem_O, hmem_S⟩
      exact hwm.trans hmc.le
    let cov : E → Set E := fun z ↦
      if hz : z ∈ Metric.closedBall (0 : E) R then (hex_z z hz).choose_spec.choose else ∅
    have hcov_open : ∀ z ∈ Metric.closedBall (0 : E) R, IsOpen (cov z) := fun z hz ↦ by
      simp only [cov, hz, ↓reduceDIte]; exact (hex_z z hz).choose_spec.choose_spec.2.1
    have hcov_sub : Metric.closedBall (0 : E) R ⊆ ⋃ z ∈ Metric.closedBall (0 : E) R, cov z :=
      fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, by
        simp only [cov, hz, ↓reduceDIte]; exact (hex_z z hz).choose_spec.choose_spec.2.2.2.1⟩
    obtain ⟨t_fin, ht_sub, ht_fin, ht_cov⟩ :=
      (isCompact_closedBall (0 : E) R).elim_finite_subcover_image hcov_open hcov_sub
    let U : Set (E × E) := Set.univ ∩ ⋂ z ∈ t_fin,
      if hz : z ∈ Metric.closedBall (0 : E) R then (hex_z z hz).choose else Set.univ
    have hU_open : IsOpen U := isOpen_univ.inter (ht_fin.isOpen_biInter fun z _ ↦ by
      split_ifs with hz
      · exact (hex_z z hz).choose_spec.choose_spec.1
      · exact isOpen_univ)
    have hU_mem : (x₀, y₀) ∈ U := ⟨mem_univ _, mem_iInter₂.mpr fun z _ ↦ by
      split_ifs with hz
      · exact (hex_z z hz).choose_spec.choose_spec.2.2.1
      · exact mem_univ _⟩
    refine ⟨U, s', v, hU_open, hU_mem, hts', fun x hx y hy z hxyU ↦ ?_⟩
    by_cases hz_ball : z ∈ Metric.closedBall (0 : E) R
    · obtain ⟨w, hw_t, hw_cov⟩ := mem_iUnion₂.mp (ht_cov hz_ball)
      have hwR : w ∈ Metric.closedBall (0 : E) R := ht_sub hw_t
      simp only [cov, hwR, ↓reduceDIte] at hw_cov
      have hxyUw : (x, y) ∈ (hex_z w hwR).choose := by
        have := mem_iInter₂.mp hxyU.2 w hw_t
        simpa [hwR] using this
      exact (hex_z w hwR).choose_spec.choose_spec.2.2.2.2 x hx y hy z hxyUw hw_cov
    · have hz_norm : R ≤ ‖z‖ := by
        have := mt (fun hle : ‖z‖ ≤ R ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
          hz_ball
        exact (not_le.mp this).le
      have hR1_le : R₁ ≤ ‖z‖ := (le_max_left R₁ (|s'| + 1)).trans hz_norm
      have hs_le : |s'| ≤ ‖z‖ := by linarith [le_trans (le_max_right R₁ (|s'| + 1)) hz_norm]
      have hle_h : s' + ⟪v, z⟫ ≤ h z := by
        calc s' + ⟪v, z⟫ ≤ |s'| + ‖v‖ * ‖z‖ :=
              add_le_add (le_abs_self s') ((le_abs_self _).trans (abs_real_inner_le_norm v z))
          _ ≤ ‖z‖ + ‖v‖ * ‖z‖ := add_le_add hs_le le_rfl
          _ = (‖v‖ + 1) * ‖z‖ := by ring
          _ ≤ h z := htail z hR1_le
      exact (EReal.coe_le_coe_iff.mpr hle_h).trans (hhc x hx y hy z)
  let G : (((E × E) × E) × ℝ) → Set (((E × E) × E) × ℝ) := fun q ↦
    if hq : q ∈ W then
      { p | p.1.1 ∈ (hex_loc q hq).choose ∧
        p.2 < (hex_loc q hq).choose_spec.choose +
          ⟪(hex_loc q hq).choose_spec.choose_spec.choose, p.1.2⟫ }
    else ∅
  have hG_open : ∀ q ∈ W, IsOpen (G q) := fun q hq ↦ by
    simp only [G, hq, ↓reduceDIte]
    exact ((hex_loc q hq).choose_spec.choose_spec.choose_spec.1.preimage
      (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt continuous_snd (continuous_const.add
        (continuous_const.inner (continuous_snd.comp continuous_fst))))
  obtain ⟨T, hTW, hT_cnt, hT_cov⟩ := TopologicalSpace.isOpen_biUnion_countable W G hG_open
  have hW_cov : W ⊆ ⋃ q ∈ T, G q := by
    rw [hT_cov]
    intro q hq
    refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
    simp only [G, hq, ↓reduceDIte]
    exact ⟨(hex_loc q hq).choose_spec.choose_spec.choose_spec.2.1,
      (hex_loc q hq).choose_spec.choose_spec.choose_spec.2.2.1⟩
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Set.not_nonempty_iff_eq_empty.mp hTe] at hW_cov
    obtain ⟨⟨x₀, y₀⟩, hx₀, hy₀⟩ := hXY_empty
    have h0W : (((x₀, y₀), (0 : E)), C₀ - 1) ∈ W :=
      ⟨⟨hx₀, hy₀⟩, (EReal.coe_lt_coe_iff.mpr (sub_one_lt C₀)).trans_le (hC₀ x₀ hx₀ y₀ hy₀ 0)⟩
    simpa using hW_cov h0W
  obtain ⟨seq, hseq⟩ := (Set.countable_iff_exists_surjective hT_ne).mp hT_cnt
  let pairA : ℕ → ℕ → AdmissibleAffineBCF X Y c := fun k m ↦
    let q := (seq k).1
    let hq := hTW (seq k).2
    let spec := hex_loc q hq
    let U := spec.choose
    let s' := spec.choose_spec.choose
    let v := spec.choose_spec.choose_spec.choose
    let Cᵥ := (exists_inner_sub_le_of_superlinearReal hh_conv hh_sup v).choose
    let hCᵥ_spec := (exists_inner_sub_le_of_superlinearReal hh_conv hh_sup v).choose_spec
    let ψ : (E × E) → ℝ :=
      if Uᶜ = ∅ then fun _ ↦ 1 else fun p ↦ min 1 ((m + 1 : ℝ) * Metric.infDist p Uᶜ)
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ]; split_ifs
      · exact continuous_const
      · exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
    have hψ_bd : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p ↦ by
      dsimp only [ψ]; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg),
          min_le_left _ _⟩
    let φ : (E × E) →ᵇ ℝ :=
      { toFun := fun p ↦ (1 - ψ p) * (-Cᵥ) + ψ p * s'
        continuous_toFun := ((continuous_const.sub hψ_cont).mul continuous_const).add
          (hψ_cont.mul continuous_const)
        map_bounded' := ⟨2 * (Cᵥ + |s'|), fun z₁ z₂ ↦ by
          rw [Real.dist_eq, abs_sub_le_iff]
          have hb (z : E × E) : |(1 - ψ z) * (-Cᵥ) + ψ z * s'| ≤ Cᵥ + |s'| := by
            have := (hψ_bd z).1; have := (hψ_bd z).2; have := hCᵥ_spec.1
            rw [abs_le]; constructor <;> nlinarith [neg_abs_le s', le_abs_self s']
          have h1 := abs_le.mp (hb z₁); have h2 := abs_le.mp (hb z₂)
          constructor <;> linarith⟩ }
    let Φ : (E × E) →ᵇ E := BoundedContinuousFunction.const (E × E) v
    ⟨(φ, Φ), fun x hx y hy z ↦ by
      have h1 := (hψ_bd (x, y)).1; have h2 := (hψ_bd (x, y)).2
      by_cases hU : (x, y) ∈ U
      · have hU_le : ((s' + ⟪v, z⟫ : ℝ) : EReal) ≤ c (x, y, z) :=
          spec.choose_spec.choose_spec.choose_spec.2.2.2 x hx y hy z hU
        have hCv_le : ((-Cᵥ + ⟪v, z⟫ : ℝ) : EReal) ≤ c (x, y, z) :=
          (EReal.coe_le_coe_iff.mpr (by linarith [hCᵥ_spec.2 z])).trans (hhc x hx y hy z)
        have hcomb : φ (x, y) + ⟪Φ (x, y), z⟫ =
            (1 - ψ (x, y)) * (-Cᵥ + ⟪v, z⟫) + ψ (x, y) * (s' + ⟪v, z⟫) := by
          simp only [φ, Φ, BoundedContinuousFunction.coe_mk, BoundedContinuousFunction.const_apply]
          ring
        by_cases hc_top : c (x, y, z) = ⊤
        · simp [hc_top]
        · have hc_bot : c (x, y, z) ≠ ⊥ := hc1_bot (x, y, z)
          have h1r : s' + ⟪v, z⟫ ≤ (c (x, y, z)).toReal := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hc_top hc_bot]; exact hU_le
          have h2r : -Cᵥ + ⟪v, z⟫ ≤ (c (x, y, z)).toReal := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hc_top hc_bot]; exact hCv_le
          rw [← EReal.coe_toReal hc_top hc_bot, EReal.coe_le_coe_iff, hcomb]
          nlinarith
      · have hne_c : Uᶜ.Nonempty := ⟨(x, y), hU⟩
        have hψ0 : ψ (x, y) = 0 := by
          simp only [ψ, hne_c.ne_empty, ↓reduceIte,
            Metric.infDist_zero_of_mem (show (x, y) ∈ Uᶜ from hU),
            mul_zero, min_eq_right zero_le_one]
        have hval_eq : φ (x, y) + ⟪Φ (x, y), z⟫ = -Cᵥ + ⟪v, z⟫ := by
          simp [φ, Φ, hψ0]
        rw [hval_eq]
        exact (EReal.coe_le_coe_iff.mpr (by linarith [hCᵥ_spec.2 z])).trans (hhc x hx y hy z)⟩
  let b : ℕ → AdmissibleAffineBCF X Y c := Nat.rec b0 fun n _ ↦
    pairA (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨b, ⟨C₀, fun _ ↦ ⟨rfl, rfl⟩, hC₀⟩, fun x hx y hy z ↦ ?_⟩
  refine le_antisymm (iSup_le fun n ↦ (b n).2 x hx y hy z) ?_
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := EReal.exists_between_coe_real hlt'
  obtain ⟨q, hqT, hqG⟩ := mem_iUnion₂.mp (hW_cov (show (((x, y), z), t) ∈ W from ⟨⟨hx, hy⟩, ht_lt⟩))
  obtain ⟨k, hk⟩ := hseq ⟨q, hqT⟩
  have hqk : (seq k).1 = q := congrArg Subtype.val hk
  have hqG' : (((x, y), z), t) ∈ G (seq k).1 := by
    rw [hqk]
    exact hqG
  simp only [G, hTW (seq k).2, ↓reduceDIte] at hqG'
  let U := (hex_loc (seq k).1 (hTW (seq k).2)).choose
  let s' := (hex_loc (seq k).1 (hTW (seq k).2)).choose_spec.choose
  let v := (hex_loc (seq k).1 (hTW (seq k).2)).choose_spec.choose_spec.choose
  have hxyU : (x, y) ∈ U := hqG'.1
  have hts' : t < s' + ⟪v, z⟫ := hqG'.2
  have hU_open : IsOpen U :=
    (hex_loc (seq k).1 (hTW (seq k).2)).choose_spec.choose_spec.choose_spec.1
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      (((pairA k m).1.1 (x, y) + ⟪(pairA k m).1.2 (x, y), z⟫ : ℝ) : EReal) =
        ((s' + ⟪v, z⟫ : ℝ) : EReal) := by
    by_cases hUc : Uᶜ = ∅
    · refine ⟨0, ?_⟩
      change ((((1 - (if Uᶜ = ∅ then (fun _ ↦ (1 : ℝ)) else
            fun p ↦ min 1 (((0 : ℕ) + 1 : ℝ) * Metric.infDist p Uᶜ)) (x, y)) *
          (-_) + (if Uᶜ = ∅ then (fun _ ↦ (1 : ℝ)) else
            fun p ↦ min 1 (((0 : ℕ) + 1 : ℝ) * Metric.infDist p Uᶜ)) (x, y) * s') +
          ⟪v, z⟫ : ℝ) : EReal) = ((s' + ⟪v, z⟫ : ℝ) : EReal)
      simp only [hUc, ↓reduceIte, sub_self, zero_mul, zero_add, one_mul]
    · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
      have hd_pos : 0 < Metric.infDist (x, y) Uᶜ :=
        (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hxyU)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd_pos
      refine ⟨m, ?_⟩
      have hmul1 : 1 ≤ (m + 1 : ℝ) * Metric.infDist (x, y) Uᶜ := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        calc 1 = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by field_simp [hpos.ne']
          _ ≤ ((m : ℝ) + 1) * Metric.infDist (x, y) Uᶜ :=
              mul_le_mul_of_nonneg_left hm.le hpos.le
      change ((((1 - (if Uᶜ = ∅ then (fun _ ↦ (1 : ℝ)) else
            fun p ↦ min 1 ((m + 1 : ℝ) * Metric.infDist p Uᶜ)) (x, y)) *
          (-_) + (if Uᶜ = ∅ then (fun _ ↦ (1 : ℝ)) else
            fun p ↦ min 1 ((m + 1 : ℝ) * Metric.infDist p Uᶜ)) (x, y) * s') +
          ⟪v, z⟫ : ℝ) : EReal) = ((s' + ⟪v, z⟫ : ℝ) : EReal)
      simp only [hUc, ↓reduceIte, min_eq_left hmul1, sub_self, zero_mul, zero_add, one_mul]
  have hn_eq : b (Nat.pair k m + 1) = pairA k m := by
    change pairA (Nat.unpair (Nat.pair k m)).1 (Nat.unpair (Nat.pair k m)).2 = pairA k m
    rw [Nat.unpair_pair]
  have hle_sup := le_iSup (fun n : ℕ ↦
    (((b n).1.1 (x, y) + ⟪(b n).1.2 (x, y), z⟫ : ℝ) : EReal)) (Nat.pair k m + 1)
  rw [hn_eq, hm] at hle_sup
  exact absurd (hle_sup.trans_lt ht_gt) (not_lt_of_ge (EReal.coe_le_coe_iff.mpr hts'.le))

end DualMinorants

end Papers.arxiv_2510_27451
