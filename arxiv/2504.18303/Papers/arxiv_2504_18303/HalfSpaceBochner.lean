module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.WeightedSobolev

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Normal-Tangential Half-Space Bochner Spaces and Exponential-Laplace Estimates

This module develops under standard Lean axioms the normal-tangential half-space Bochner spaces
$L^2(\mathbb{R}^\pm; H^s_\gamma(\mathbb{R}^2))$, the complex Bochner–Fubini linear isometry
$L^2(\mu; L^2(\nu; \mathbb{C})) \to_{\ell i} L^2(\mu \otimes \nu; \mathbb{C})$, jointly
measurable frequency-normal representatives $\hat{\mathcal{K}}^\pm(\delta, \eta, y)$ with
exact Fubini–Plancherel norm identities, and the exponential-Laplace $L^2(0, \infty)$
Cauchy–Schwarz bound for Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of current
vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`.

## Main declarations

* `Papers.arxiv_2504_18303.UpperHalfSpaceSobolev`,
  `Papers.arxiv_2504_18303.LowerHalfSpaceSobolev`,
  `Papers.arxiv_2504_18303.reflectLowerToUpper`:
  half-space Bochner spaces $L^2(\mathbb{R}^\pm; H^s_\gamma(\mathbb{R}^2))$ and isometric
  reflection $K^- \mapsto (y \mapsto K^-(-y))$.
* `Papers.arxiv_2504_18303.bochnerFubiniComplexL2`,
  `Papers.arxiv_2504_18303.bochnerFubiniComplexL2_ae_section`:
  complex Bochner–Fubini linear isometry and sectionwise almost-everywhere recovery.
* `Papers.arxiv_2504_18303.upperHalfFourierHat`, `Papers.arxiv_2504_18303.lowerHalfFourierHat`,
  `Papers.arxiv_2504_18303.integral_freqWeight_upperHalfFourierHat_eq_norm_sq`,
  `Papers.arxiv_2504_18303.integral_freqWeight_lowerHalfFourierHat_eq_norm_sq`:
  jointly measurable frequency-normal representatives, tangential section recovery, normal
  $L^2(0, \infty)$ section regularity, and exact Fubini–Plancherel norm identities.
* `Papers.arxiv_2504_18303.integrableOn_exp_neg_mul_Ioi`,
  `Papers.arxiv_2504_18303.norm_integral_exp_neg_mul_Ioi_sq_le`:
  exponential-Laplace $L^2(0, \infty)$ integrability and Cauchy–Schwarz estimate for
  $\mathrm{Re}\,\mu > 0$.

## Source correspondence

* `main.tex`, Section 2, Notation 2.3 (lines 728–731):
  `UpperHalfSpaceSobolev`, `LowerHalfSpaceSobolev`, `norm_sq_upperHalfSpaceSobolev`,
  `norm_sq_lowerHalfSpaceSobolev`, `upperHalfFourierHat`, `lowerHalfFourierHat`,
  `integral_freqWeight_upperHalfFourierHat_eq_norm_sq`,
  `integral_freqWeight_lowerHalfFourierHat_eq_norm_sq`.
* `main.tex`, Section 6 (normal-mode Cauchy–Schwarz step):
  `integrableOn_exp_neg_mul_Ioi`, `norm_integral_exp_neg_mul_Ioi_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_18303

/-! ### 1. Half-Space Bochner Spaces $L^2(\mathbb{R}^\pm; H^s_\gamma)$ -/

/-- Upper half-space normal-tangential Bochner space
$L^2(\mathbb{R}^+; H^s_\gamma(\mathbb{R}^2))$. -/
abbrev UpperHalfSpaceSobolev (s γ : ℝ) [Fact (0 < γ)] : Type :=
  Lp (WeightedSobolevSpace s γ) 2 (volume.restrict (Set.Ioi (0 : ℝ)))

/-- Definitional unfolding of `UpperHalfSpaceSobolev`. -/
theorem UpperHalfSpaceSobolev_def (s γ : ℝ) [Fact (0 < γ)] :
    UpperHalfSpaceSobolev s γ =
      Lp (WeightedSobolevSpace s γ) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := rfl

/-- Lower half-space normal-tangential Bochner space
$L^2(\mathbb{R}^-; H^s_\gamma(\mathbb{R}^2))$. -/
abbrev LowerHalfSpaceSobolev (s γ : ℝ) [Fact (0 < γ)] : Type :=
  Lp (WeightedSobolevSpace s γ) 2 (volume.restrict (Set.Iio (0 : ℝ)))

/-- Definitional unfolding of `LowerHalfSpaceSobolev`. -/
theorem LowerHalfSpaceSobolev_def (s γ : ℝ) [Fact (0 < γ)] :
    LowerHalfSpaceSobolev s γ =
      Lp (WeightedSobolevSpace s γ) 2 (volume.restrict (Set.Iio (0 : ℝ))) := rfl

/-- Exact Bochner norm-squared formula on `UpperHalfSpaceSobolev s γ`. -/
theorem norm_sq_upperHalfSpaceSobolev {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    ‖Kpos‖ ^ 2 = ∫ y in Set.Ioi (0 : ℝ), ‖(Kpos : ℝ → WeightedSobolevSpace s γ) y‖ ^ 2 :=
  lp_two_norm_sq_eq_integral Kpos

private lemma measurePreserving_neg_Ioi_Iio :
    MeasurePreserving Neg.neg
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
      ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))) where
  measurable := measurable_neg
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs]
    nth_rw 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [Measure.map_apply measurable_neg (hs.inter measurableSet_Iio)]
    congr 1; ext y
    exact and_congr_right fun _ ↦ neg_lt_zero.symm

private lemma measurePreserving_neg_Iio_Ioi :
    MeasurePreserving Neg.neg
      ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)))
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) where
  measurable := measurable_neg
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs]
    nth_rw 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [Measure.map_apply measurable_neg (hs.inter measurableSet_Ioi)]
    congr 1; ext y
    exact and_congr_right fun _ ↦ neg_pos.symm

/-- Exact Bochner norm-squared formula on `LowerHalfSpaceSobolev s γ`. -/
theorem norm_sq_lowerHalfSpaceSobolev {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    ‖Kneg‖ ^ 2 = ∫ y in Set.Ioi (0 : ℝ), ‖(Kneg : ℝ → WeightedSobolevSpace s γ) (-y)‖ ^ 2 := by
  rw [lp_two_norm_sq_eq_integral Kneg,
    integral_comp_neg_Ioi (0 : ℝ) (fun y ↦ ‖(Kneg : ℝ → WeightedSobolevSpace s γ) y‖ ^ 2),
    neg_zero, MeasureTheory.integral_Iic_eq_integral_Iio]

/-- Linear isometric reflection `Kneg ↦ (y ↦ Kneg (-y))` identifying `LowerHalfSpaceSobolev s γ`
with `UpperHalfSpaceSobolev s γ`. -/
def reflectLowerToUpper {s γ : ℝ} [Fact (0 < γ)] :
    LowerHalfSpaceSobolev s γ ≃ₗᵢ[ℂ] UpperHalfSpaceSobolev s γ where
  toFun Kneg := Lp.compMeasurePreserving Neg.neg measurePreserving_neg_Ioi_Iio Kneg
  invFun Kpos := Lp.compMeasurePreserving Neg.neg measurePreserving_neg_Iio_Ioi Kpos
  left_inv Kneg := by
    dsimp only; rw [← Lp.compMeasurePreserving_comp_apply]; simp
  right_inv Kpos := by
    dsimp only; rw [← Lp.compMeasurePreserving_comp_apply]; simp
  map_add' := map_add _
  map_smul' c Kneg := by
    apply MeasureTheory.Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (c • Kneg) measurePreserving_neg_Ioi_Iio
    have h2 := measurePreserving_neg_Ioi_Iio.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul c Kneg)
    have h3 := Lp.coeFn_smul c
      (Lp.compMeasurePreserving Neg.neg measurePreserving_neg_Ioi_Iio Kneg)
    have h4 := Lp.coeFn_compMeasurePreserving Kneg measurePreserving_neg_Ioi_Iio
    filter_upwards [h1, h2, h3, h4] with y hy₁ hy₂ hy₃ hy₄
    dsimp only [Function.comp_apply] at hy₁ hy₂ hy₄
    rw [RingHom.id_apply, hy₁, hy₂, hy₃, Pi.smul_apply, Pi.smul_apply, hy₄]
  norm_map' Kneg := Lp.norm_compMeasurePreserving Kneg measurePreserving_neg_Ioi_Iio

/-- Almost-everywhere evaluation of `reflectLowerToUpper Kneg` on `Set.Ioi 0`. -/
theorem coeFn_reflectLowerToUpper {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    (reflectLowerToUpper Kneg : ℝ → WeightedSobolevSpace s γ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun y ↦ Kneg (-y) :=
  Lp.coeFn_compMeasurePreserving Kneg measurePreserving_neg_Ioi_Iio

/-! ### 2. Complex Bochner–Fubini Linear Isometry -/

private lemma aestronglyMeasurable_uncurrySimple_complex {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (s : SimpleFunc α (Lp ℂ 2 ν)) :
    AEStronglyMeasurable (fun p : α × β ↦ (s p.1 : β → ℂ) p.2) (μ.prod ν) := by
  have hsum : (fun p : α × β ↦ (s p.1 : β → ℂ) p.2) =
      fun p : α × β ↦ ∑ y ∈ s.range, ((s ⁻¹' {y}) ×ˢ Set.univ).indicator
        (fun q : α × β ↦ (y : β → ℂ) q.2) p := by
    ext ⟨a, b⟩
    have ha_mem : s a ∈ s.range := SimpleFunc.mem_range_self s a
    rw [Finset.sum_eq_single (s a)]
    · exact (Set.indicator_of_mem (⟨rfl, Set.mem_univ b⟩ : (a, b) ∈ (s ⁻¹' {s a}) ×ˢ Set.univ)
        (fun q : α × β ↦ (s a : β → ℂ) q.2)).symm
    · intro y _ hy
      exact Set.indicator_of_notMem
        (fun h : (a, b) ∈ (s ⁻¹' {y}) ×ˢ Set.univ ↦ hy h.1.symm)
        (fun q : α × β ↦ (y : β → ℂ) q.2)
    · intro hnot; exact False.elim (hnot ha_mem)
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum s.range fun y _ ↦ ?_
  have hy_snd : AEStronglyMeasurable (fun q : α × β ↦ (y : β → ℂ) q.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable y).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact hy_snd.indicator ((s.measurableSet_fiber y).prod MeasurableSet.univ)

private lemma eLpNorm_uncurrySimple_complex_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    (s : SimpleFunc α (Lp ℂ 2 ν)) :
    eLpNorm (fun p : α × β ↦ (s p.1 : β → ℂ) p.2) 2 (μ.prod ν) = eLpNorm s 2 μ := by
  have hasm := aestronglyMeasurable_uncurrySimple_complex (μ := μ) s
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hasm, ← eLpNorm_eNorm s s.aestronglyMeasurable]
  refine eLpNorm_congr_ae (.of_forall fun a ↦ ?_); dsimp only; exact (Lp.eNorm_def (s a)).symm

private def bochnerFubiniSubmodule {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Submodule ℂ (Lp (Lp ℂ 2 ν) 2 μ) where
  carrier := (Lp.simpleFunc (Lp ℂ 2 ν) 2 μ : Set (Lp (Lp ℂ 2 ν) 2 μ))
  zero_mem' := (Lp.simpleFunc (Lp ℂ 2 ν) 2 μ).zero_mem
  add_mem' ha hb := (Lp.simpleFunc (Lp ℂ 2 ν) 2 μ).add_mem ha hb
  smul_mem' c x hx := by
    rcases hx with ⟨s, hs⟩; refine ⟨c • s, ?_⟩
    calc (AEEqFun.mk (⇑(c • s)) (c • s).aestronglyMeasurable : α →ₘ[μ] Lp ℂ 2 ν)
        = c • (AEEqFun.mk (⇑s) s.aestronglyMeasurable : α →ₘ[μ] Lp ℂ 2 ν) :=
          (AEEqFun.smul_mk c s s.aestronglyMeasurable).symm
      _ = c • (x : α →ₘ[μ] Lp ℂ 2 ν) := by rw [hs]
      _ = ((c • x : Lp (Lp ℂ 2 ν) 2 μ) : α →ₘ[μ] Lp ℂ 2 ν) := rfl

private lemma memLp_uncurrySimple_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] (x : bochnerFubiniSubmodule μ ν) :
    MemLp (fun p : α × β ↦
      ((Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ) p.1 : β → ℂ))
        p.2) 2 (μ.prod ν) := by
  rw [memLp_iff, eLpNorm_uncurrySimple_complex_eq]
  exact (Lp.simpleFunc.memLp (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)).eLpNorm_lt_top

private def bochnerFubiniSimpleLinear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    bochnerFubiniSubmodule μ ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun x := (memLp_uncurrySimple_complex x).toLp
    (fun p : α × β ↦
      ((Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ) p.1 : β → ℂ)) p.2)
  map_add' x y := by
    let sx := Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
    let sy := Lp.simpleFunc.toSimpleFunc (⟨y.1, y.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
    let sxy := Lp.simpleFunc.toSimpleFunc
      (⟨(x + y).1, (x + y).2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
    have hae_a : ∀ᵐ a ∂μ, sxy a = sx a + sy a := by
      have h1 := Lp.simpleFunc.toSimpleFunc_eq_toFun
        (⟨(x + y).1, (x + y).2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
      have h2 := Lp.coeFn_add x.1 y.1
      have h3 := Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
      have h4 := Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨y.1, y.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
      filter_upwards [h1, h2, h3, h4] with a h1a h2a h3a h4a
      change sxy a = ((x.1 + y.1 : Lp (Lp ℂ 2 ν) 2 μ) : α → Lp ℂ 2 ν) a at h1a
      rw [h1a, h2a, Pi.add_apply, h3a, h4a]
    have hae_b : ∀ᵐ b ∂ν, ∀ u ∈ sx.range, ∀ v ∈ sy.range,
        ((u + v : Lp ℂ 2 ν) : β → ℂ) b = (u : β → ℂ) b + (v : β → ℂ) b :=
      (ae_ball_iff sx.range.countable_toSet).mpr fun u _ ↦
        (ae_ball_iff sy.range.countable_toSet).mpr fun v _ ↦ Lp.coeFn_add u v
    have hae_prod : (fun p : α × β ↦ (sxy p.1 : β → ℂ) p.2) =ᵐ[μ.prod ν]
        (fun p : α × β ↦ (sx p.1 : β → ℂ) p.2) + fun p : α × β ↦ (sy p.1 : β → ℂ) p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_a,
        Measure.quasiMeasurePreserving_snd.ae hae_b] with ⟨a, b⟩ ha hb
      rw [ha, Pi.add_apply]
      exact hb (sx a) (SimpleFunc.mem_range_self sx a) (sy a) (SimpleFunc.mem_range_self sy a)
    apply Lp.ext
    exact ((memLp_uncurrySimple_complex (x + y)).coeFn_toLp.trans hae_prod).trans
      (((memLp_uncurrySimple_complex x).coeFn_toLp.symm.add
        (memLp_uncurrySimple_complex y).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' c x := by
    let sx := Lp.simpleFunc.toSimpleFunc (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
    let scx := Lp.simpleFunc.toSimpleFunc
      (⟨(c • x).1, (c • x).2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
    have hae_a : ∀ᵐ a ∂μ, scx a = c • sx a := by
      have h1 := Lp.simpleFunc.toSimpleFunc_eq_toFun
        (⟨(c • x).1, (c • x).2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
      have h2 := Lp.coeFn_smul c x.1
      have h3 := Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)
      filter_upwards [h1, h2, h3] with a h1a h2a h3a
      change scx a = ((c • x.1 : Lp (Lp ℂ 2 ν) 2 μ) : α → Lp ℂ 2 ν) a at h1a
      rw [h1a, h2a, Pi.smul_apply, h3a]
    have hae_b : ∀ᵐ b ∂ν, ∀ u ∈ sx.range,
        ((c • u : Lp ℂ 2 ν) : β → ℂ) b = c * (u : β → ℂ) b :=
      (ae_ball_iff sx.range.countable_toSet).mpr fun u _ ↦ Lp.coeFn_smul c u
    have hae_prod : (fun p : α × β ↦ (scx p.1 : β → ℂ) p.2) =ᵐ[μ.prod ν]
        c • fun p : α × β ↦ (sx p.1 : β → ℂ) p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_a,
        Measure.quasiMeasurePreserving_snd.ae hae_b] with ⟨a, b⟩ ha hb
      rw [ha, Pi.smul_apply, smul_eq_mul]
      exact hb (sx a) (SimpleFunc.mem_range_self sx a)
    apply Lp.ext
    exact ((memLp_uncurrySimple_complex (c • x)).coeFn_toLp.trans hae_prod).trans
      (((memLp_uncurrySimple_complex x).coeFn_toLp.symm.const_smul c).trans
        (Lp.coeFn_smul _ _).symm)

private lemma denseRange_bochnerFubiniSubmodule {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) :
    DenseRange (bochnerFubiniSubmodule μ ν).subtype := by
  rw [denseRange_iff_closure_range]
  have hrange : Set.range (bochnerFubiniSubmodule μ ν).subtype =
      (Lp.simpleFunc (Lp ℂ 2 ν) 2 μ : Set _) := by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [hrange]
  exact (Lp.simpleFunc.dense (E := Lp ℂ 2 ν) (p := 2) (μ := μ) ENNReal.ofNat_ne_top).closure_eq

private lemma norm_bochnerFubiniSimpleLinear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] (x : bochnerFubiniSubmodule μ ν) :
    ‖bochnerFubiniSimpleLinear μ ν x‖ = ‖(bochnerFubiniSubmodule μ ν).subtype x‖ := by
  change ‖(memLp_uncurrySimple_complex x).toLp _‖ = ‖x.1‖
  rw [Lp.norm_toLp, eLpNorm_uncurrySimple_complex_eq, Lp.norm_def]; congr 1
  exact eLpNorm_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun
    (⟨x.1, x.2⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ))

/-- **Complex Bochner–Fubini linear isometry**: canonical `ℂ`-linear isometric embedding
`Lp (Lp ℂ 2 ν) 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν)` for $\sigma$-finite measure $\nu$. -/
def bochnerFubiniComplexL2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    Lp (Lp ℂ 2 ν) 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  (bochnerFubiniSimpleLinear μ ν).extendOfIsometry
    (denseRange_bochnerFubiniSubmodule μ ν) (norm_bochnerFubiniSimpleLinear μ ν)

private lemma ae_tendsto_zero_of_eLpNorm_two_le_geometric {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ → α → ℝ≥0∞}
    (hd : ∀ n, AEMeasurable (d n) μ)
    (hle : ∀ n, eLpNorm (d n) 2 μ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) :
    ∀ᵐ a ∂μ, Tendsto (fun n ↦ d n a) atTop (𝓝 0) := by
  have hlint : ∀ n, ∫⁻ a, d n a ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) := fun n ↦ by
    have h1 := hle n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hd n).aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (zero_le_two : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two] at h2
    refine h2.trans_eq ?_; congr 1; rw [sq, ← mul_pow]; norm_num
  have hsum_lt : ∫⁻ a, (∑' n : ℕ, d n a ^ (2 : ℝ)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hd n).pow_const (2 : ℝ)]
    have hsum_real : Summable fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ n :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    calc ∑' n : ℕ, ∫⁻ a, d n a ^ (2 : ℝ) ∂μ
        ≤ ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) := tsum_le_tsum hlint
      _ = ENNReal.ofReal (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ a ∂μ, (∑' n : ℕ, d n a ^ (2 : ℝ)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦ (hd n).pow_const (2 : ℝ)) hsum_lt.ne
  filter_upwards [hae_fin] with a ha
  have hsq_tend : Tendsto (fun n ↦ d n a ^ (2 : ℝ)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne
  have hhalf := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0
  have h0 : (0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  rw [h0] at hhalf
  refine (hhalf.comp hsq_tend).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

/-- Sectionwise almost-everywhere specification of `bochnerFubiniComplexL2`: for $\mu$-a.e. `a`,
the section `b ↦ bochnerFubiniComplexL2 μ ν F (a, b)` agrees $\nu$-a.e. with `F a`. -/
theorem bochnerFubiniComplexL2_ae_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    (F : Lp (Lp ℂ 2 ν) 2 μ) :
    ∀ᵐ a ∂μ, (fun b ↦ (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) (a, b)) =ᵐ[ν]
      (F a : β → ℂ) := by
  have hsimple : ∀ g ∈ Lp.simpleFunc (Lp ℂ 2 ν) 2 μ,
      ∀ᵐ a ∂μ, (fun b ↦ (bochnerFubiniComplexL2 μ ν g : α × β → ℂ) (a, b)) =ᵐ[ν]
        (g a : β → ℂ) := by
    intro g hg
    let x : bochnerFubiniSubmodule μ ν := ⟨g, hg⟩
    have happly : bochnerFubiniComplexL2 μ ν g = bochnerFubiniSimpleLinear μ ν x := by
      unfold bochnerFubiniComplexL2
      exact (bochnerFubiniSimpleLinear μ ν).extendOfIsometry_eq
        (denseRange_bochnerFubiniSubmodule μ ν) (norm_bochnerFubiniSimpleLinear μ ν) x
    have hae_prod : (bochnerFubiniComplexL2 μ ν g : α × β → ℂ) =ᵐ[μ.prod ν]
        fun p : α × β ↦
          ((Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ) p.1 : β → ℂ))
            p.2 :=
      happly ▸ (memLp_uncurrySimple_complex x).coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod,
      Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨g, hg⟩ : Lp.simpleFunc (Lp ℂ 2 ν) 2 μ)]
      with a ha₁ ha₂
    rw [← ha₂]; exact ha₁
  have hdense := Lp.simpleFunc.dense (E := Lp ℂ 2 ν) (p := 2) (μ := μ) ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ g ∈ Lp.simpleFunc (Lp ℂ 2 ν) 2 μ, ‖g - F‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq.symm ▸ Set.mem_univ F)
      ((2 : ℝ)⁻¹ ^ n) (by positivity)
    have hnorm : ‖g - F‖ = dist F g := by rw [dist_comm, dist_eq_norm]
    exact ⟨g, hg, hnorm ▸ hdist.le⟩
  choose g hg_mem hg_norm using hex
  have hd₁ : ∀ᵐ a ∂μ, Tendsto (fun n ↦ ‖(g n a : Lp ℂ 2 ν) - F a‖ₑ) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_eLpNorm_two_le_geometric (fun n ↦ ?_) (fun n ↦ ?_)
    · exact ((Lp.aestronglyMeasurable (g n)).sub (Lp.aestronglyMeasurable F)).eNorm
    · have heq : eLpNorm (fun a ↦ ‖(g n a : Lp ℂ 2 ν) - F a‖ₑ) 2 μ = eLpNorm (g n - F) 2 μ := by
        rw [eLpNorm_eNorm (fun a ↦ (g n a : Lp ℂ 2 ν) - F a)
          ((Lp.aestronglyMeasurable (g n)).sub (Lp.aestronglyMeasurable F))]
        exact eLpNorm_congr_ae (Lp.coeFn_sub (g n) F).symm
      rw [heq, ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hd₂ : ∀ᵐ a ∂μ, Tendsto (fun n ↦
      eLpNorm (fun b ↦ (bochnerFubiniComplexL2 μ ν (g n) : α × β → ℂ) (a, b) -
        (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) (a, b)) 2 ν) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_eLpNorm_two_le_geometric (fun n ↦ ?_) (fun n ↦ ?_)
    · let Δ : α × β → ℂ := fun p ↦ (bochnerFubiniComplexL2 μ ν (g n) : α × β → ℂ) p -
        (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) p
      have hΔ : Measurable Δ :=
        (AEEqFun.measurable (bochnerFubiniComplexL2 μ ν (g n)).1).sub
          (AEEqFun.measurable (bochnerFubiniComplexL2 μ ν F).1)
      have h1 : Measurable fun a ↦ eLpNorm (fun b ↦ ‖Δ (a, b)‖ₑ) 2 ν :=
        hΔ.eNorm.eLpNorm_prod_right (p := 2) (ν := ν)
      refine h1.aemeasurable.congr (.of_forall fun a ↦ ?_)
      exact eLpNorm_eNorm (fun b ↦ Δ (a, b))
        (hΔ.comp measurable_prodMk_left).aestronglyMeasurable
    · let Δ : α × β → ℂ := fun p ↦ (bochnerFubiniComplexL2 μ ν (g n) : α × β → ℂ) p -
        (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) p
      have hΔ : AEStronglyMeasurable Δ (μ.prod ν) :=
        ((Lp.aestronglyMeasurable (bochnerFubiniComplexL2 μ ν (g n))).sub
          (Lp.aestronglyMeasurable (bochnerFubiniComplexL2 μ ν F)))
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hΔ]
      have hsub := Lp.coeFn_sub (bochnerFubiniComplexL2 μ ν (g n)) (bochnerFubiniComplexL2 μ ν F)
      have hΔeq : eLpNorm Δ 2 (μ.prod ν) =
          eLpNorm (bochnerFubiniComplexL2 μ ν (g n) - bochnerFubiniComplexL2 μ ν F) 2 (μ.prod ν) :=
        eLpNorm_congr_ae hsub.symm
      rw [hΔeq, ← Lp.eNorm_def, ← map_sub, ← ofReal_norm, LinearIsometry.norm_map]
      exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hall_simple : ∀ᵐ a ∂μ, ∀ n : ℕ,
      (fun b ↦ (bochnerFubiniComplexL2 μ ν (g n) : α × β → ℂ) (a, b)) =ᵐ[ν] (g n a : β → ℂ) :=
    ae_all_iff.mpr fun n ↦ hsimple (g n) (hg_mem n)
  have hae_mem : ∀ᵐ a ∂μ,
      MemLp (fun b ↦ (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) (a, b)) 2 ν :=
    (Lp.memLp (bochnerFubiniComplexL2 μ ν F)).ae_memLp_prod_right
  filter_upwards [hd₁, hd₂, hall_simple, hae_mem] with a ha₁ ha₂ ha_eq ha_mem
  let Ga : Lp ℂ 2 ν := ha_mem.toLp (fun b ↦ (bochnerFubiniComplexL2 μ ν F : α × β → ℂ) (a, b))
  have ht₁ : Tendsto (fun n ↦ (g n a : Lp ℂ 2 ν)) atTop (𝓝 (F a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ha₁
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun n ↦ by simp [dist_eq_norm, ← toReal_eNorm]
  have ht₂ : Tendsto (fun n ↦ (g n a : Lp ℂ 2 ν)) atTop (𝓝 Ga) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ha₂
    rw [ENNReal.toReal_zero] at hto
    refine hto.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [dist_eq_norm, Lp.norm_def]
    congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [ha_eq n, ha_mem.coeFn_toLp, Lp.coeFn_sub (g n a) Ga] with b hb₁ hb₂ hb₃
    rw [hb₃, Pi.sub_apply, hb₁, hb₂]
  have hGa_eq : Ga = F a := tendsto_nhds_unique ht₂ ht₁
  exact ha_mem.coeFn_toLp.symm.trans (hGa_eq ▸ EventuallyEq.rfl)

/-! ### 3. Jointly Measurable Frequency-Normal Representatives & Fubini–Plancherel Identities -/

/-- Jointly measurable frequency-normal representative $\hat{\mathcal{K}}^+(\delta, \eta, y)$ for
`Kpos : UpperHalfSpaceSobolev s γ`. -/
def upperHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℂ :=
  (((2 * Real.pi) * freqWeight γ ξ ^ (-s) : ℝ) : ℂ) *
    (bochnerFubiniComplexL2 (volume.restrict (Set.Ioi (0 : ℝ))) volume
      ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos) :
        ℝ × EuclideanSpace ℝ (Fin 2) → ℂ) (y, ξ)

/-- Definitional unfolding of `upperHalfFourierHat`. -/
theorem upperHalfFourierHat_def {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    upperHalfFourierHat Kpos ξ y =
      (((2 * Real.pi) * freqWeight γ ξ ^ (-s) : ℝ) : ℂ) *
        (bochnerFubiniComplexL2 (volume.restrict (Set.Ioi (0 : ℝ))) volume
          ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos) :
            ℝ × EuclideanSpace ℝ (Fin 2) → ℂ) (y, ξ) := by
  unfold upperHalfFourierHat; rfl

/-- Jointly measurable frequency-normal representative $\hat{\mathcal{K}}^-(\delta, \eta, y)$ (for
$y > 0$, representing the reflected lower half-space profile $K^-(-y)$) for
`Kneg : LowerHalfSpaceSobolev s γ`. -/
def lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℂ :=
  upperHalfFourierHat (reflectLowerToUpper Kneg) ξ y

/-- Definitional unfolding of `lowerHalfFourierHat`. -/
theorem lowerHalfFourierHat_def {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    lowerHalfFourierHat Kneg ξ y = upperHalfFourierHat (reflectLowerToUpper Kneg) ξ y := by
  unfold lowerHalfFourierHat; rfl

/-- Joint measurability of `(ξ, y) ↦ upperHalfFourierHat Kpos ξ y`. -/
@[fun_prop] theorem measurable_uncurry_upperHalfFourierHat {s γ : ℝ} [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    Measurable (Function.uncurry (upperHalfFourierHat Kpos)) := by
  unfold upperHalfFourierHat
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (((2 * Real.pi) * freqWeight γ p.1 ^ (-s) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((measurable_freqWeight_rpow hγ.out (-s)).comp measurable_fst))
  have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (bochnerFubiniComplexL2 (volume.restrict (Set.Ioi (0 : ℝ))) volume
        ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos) :
          ℝ × EuclideanSpace ℝ (Fin 2) → ℂ) (p.2, p.1) :=
    (AEEqFun.measurable _).comp measurable_swap
  exact h1.mul h2

/-- Joint measurability of `(ξ, y) ↦ lowerHalfFourierHat Kneg ξ y`. -/
@[fun_prop] theorem measurable_uncurry_lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    Measurable (Function.uncurry (lowerHalfFourierHat Kneg)) := by
  unfold lowerHalfFourierHat
  exact measurable_uncurry_upperHalfFourierHat (reflectLowerToUpper Kneg)

/-- **(1) Tangential section recovery (`UpperHalfSpaceSobolev`)**: for a.e. $y \in (0, \infty)$,
$\xi \mapsto \mathrm{upperHalfFourierHat}(K^+)(\xi, y)$ agrees a.e. with
`dampedFourier (Kpos y)`. -/
theorem upperHalfFourierHat_ae_eq_dampedFourier {s γ : ℝ} [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (fun ξ ↦ upperHalfFourierHat Kpos ξ y) =ᵐ[volume] dampedFourier (Kpos y) := by
  let L := (weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [bochnerFubiniComplexL2_ae_section (L.compLp Kpos), L.coeFn_compLp Kpos]
    with y hy₁ hy₂
  have hy₃ : ((L.compLp Kpos) y : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier (Kpos y) ξ := by
    rw [hy₂]; exact coeFn_weightedFourierIso s γ (Kpos y)
  filter_upwards [hy₁, hy₃] with ξ hξ₁ hξ₂
  rw [upperHalfFourierHat_def, hξ₁, hξ₂]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc : ((2 * Real.pi) * freqWeight γ ξ ^ (-s)) *
      ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s) = 1 := by
    calc ((2 * Real.pi) * freqWeight γ ξ ^ (-s)) * ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s)
        = ((2 * Real.pi) * (2 * Real.pi)⁻¹) * (freqWeight γ ξ ^ (-s) * freqWeight γ ξ ^ s) := by
          ring
      _ = 1 := by
        rw [mul_inv_cancel₀ hpi, ← freqWeight_rpow_add hγ.out, neg_add_cancel, Real.rpow_zero,
          one_mul]
  calc (((2 * Real.pi) * freqWeight γ ξ ^ (-s) : ℝ) : ℂ) *
        ((((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) * dampedFourier (Kpos y) ξ)
      = ((((2 * Real.pi) * freqWeight γ ξ ^ (-s)) *
          ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s) : ℝ) : ℂ) * dampedFourier (Kpos y) ξ := by
        push_cast; ring
    _ = dampedFourier (Kpos y) ξ := by rw [hc]; simp

/-- **(1') Tangential section recovery (`LowerHalfSpaceSobolev`)**: for a.e. $y \in (0, \infty)$,
$\xi \mapsto \mathrm{lowerHalfFourierHat}(K^-)(\xi, y)$ agrees a.e. with
`dampedFourier (Kneg (-y))`. -/
theorem lowerHalfFourierHat_ae_eq_dampedFourier {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (fun ξ ↦ lowerHalfFourierHat Kneg ξ y) =ᵐ[volume] dampedFourier (Kneg (-y)) := by
  filter_upwards [upperHalfFourierHat_ae_eq_dampedFourier (reflectLowerToUpper Kneg),
    coeFn_reflectLowerToUpper Kneg] with y hy₁ hy₂
  simp_rw [lowerHalfFourierHat_def, ← hy₂]; exact hy₁

/-- **(2) Normal $L^2(0, \infty)$ section regularity (`UpperHalfSpaceSobolev`)**: for a.e. $\xi$,
`y ↦ upperHalfFourierHat Kpos ξ y` belongs to `MemLp · 2 (volume.restrict (Set.Ioi 0))`. -/
theorem ae_memLp_upperHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (fun y ↦ upperHalfFourierHat Kpos ξ y) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let ν₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let Ψ := bochnerFubiniComplexL2 μpos ν₂
    ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos)
  have hswap : MeasurePreserving Prod.swap (ν₂.prod μpos) (μpos.prod ν₂) :=
    Measure.measurePreserving_swap
  have hΨ_swap : MemLp (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (Ψ : _ → ℂ) (p.2, p.1))
      2 (ν₂.prod μpos) := (Lp.memLp Ψ).comp_measurePreserving hswap
  filter_upwards [hΨ_swap.ae_memLp_prod_right] with ξ hξ
  simp_rw [upperHalfFourierHat_def]
  exact hξ.const_mul (((2 * Real.pi) * freqWeight γ ξ ^ (-s) : ℝ) : ℂ)

/-- Square-integrability on $(0, \infty)$ of `y ↦ ‖upperHalfFourierHat Kpos ξ y‖ ^ 2` for a.e.
$\xi$. -/
theorem ae_integrableOn_norm_sq_upperHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      IntegrableOn (fun y ↦ ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  filter_upwards [ae_memLp_upperHalfFourierHat Kpos] with ξ hξ
  exact (memLp_two_iff_integrable_sq_norm hξ.aestronglyMeasurable).mp hξ

/-- **(2') Normal $L^2(0, \infty)$ section regularity (`LowerHalfSpaceSobolev`)**. -/
theorem ae_memLp_lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (fun y ↦ lowerHalfFourierHat Kneg ξ y) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  simp_rw [lowerHalfFourierHat_def]
  exact ae_memLp_upperHalfFourierHat (reflectLowerToUpper Kneg)

/-- Square-integrability on $(0, \infty)$ of `y ↦ ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2` for a.e.
$\xi$. -/
theorem ae_integrableOn_norm_sq_lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      IntegrableOn (fun y ↦ ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  simp_rw [lowerHalfFourierHat_def]
  exact ae_integrableOn_norm_sq_upperHalfFourierHat (reflectLowerToUpper Kneg)

private lemma pointwise_weighted_integral_upperHalfFourierHat {s γ : ℝ} [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        (∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) =
      ∫ y in Set.Ioi (0 : ℝ),
        ‖(bochnerFubiniComplexL2 (volume.restrict (Set.Ioi (0 : ℝ))) volume
          ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos) :
            ℝ × EuclideanSpace ℝ (Fin 2) → ℂ) (y, ξ)‖ ^ 2 := by
  let Ψ := bochnerFubiniComplexL2 (volume.restrict (Set.Ioi (0 : ℝ))) volume
    ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos)
  have hc_nonneg : 0 ≤ (2 * Real.pi) * freqWeight γ ξ ^ (-s) :=
    mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
  have h2neg : 2 * (-s) = -(2 * s) := by ring
  have hnorm : ∀ y : ℝ, ‖upperHalfFourierHat Kpos ξ y‖ ^ 2 =
      ((2 * Real.pi) ^ 2 * freqWeight γ ξ ^ (-(2 * s))) * ‖(Ψ : _ → ℂ) (y, ξ)‖ ^ 2 := fun y ↦ by
    rw [upperHalfFourierHat_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg,
      mul_pow, mul_pow]
    change (2 * Real.pi) ^ 2 * (freqWeight γ ξ ^ (-s)) ^ 2 * ‖(Ψ : _ → ℂ) (y, ξ)‖ ^ 2 = _
    rw [sq_freqWeight_rpow (-s) γ ξ, h2neg, mul_assoc]
  simp_rw [hnorm, integral_const_mul, ← mul_assoc]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hcancel : (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
      ((2 * Real.pi) ^ 2 * freqWeight γ ξ ^ (-(2 * s))) = 1 := by
    calc (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
          ((2 * Real.pi) ^ 2 * freqWeight γ ξ ^ (-(2 * s)))
        = ((2 * Real.pi)⁻¹ ^ 2 * (2 * Real.pi) ^ 2) *
            (freqWeight γ ξ ^ (2 * s) * freqWeight γ ξ ^ (-(2 * s))) := by ring
      _ = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hpi, one_pow, ← freqWeight_rpow_add hγ.out, add_neg_cancel,
          Real.rpow_zero, one_mul]
  rw [mul_assoc ((2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s)), hcancel, one_mul]

/-- **(3a) Fubini–Plancherel integrability (`UpperHalfSpaceSobolev`)**. -/
theorem integrable_freqWeight_upperHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        ∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) volume := by
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let ν₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let Ψ := bochnerFubiniComplexL2 μpos ν₂
    ((weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap.compLp Kpos)
  have hΨ_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖(Ψ : _ → ℂ) p‖ ^ 2)
      (μpos.prod ν₂) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ)).mp (Lp.memLp Ψ)
  have hswap : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖(Ψ : _ → ℂ) (p.2, p.1)‖ ^ 2)
      (ν₂.prod μpos) := Measure.measurePreserving_swap.integrable_comp_of_integrable hΨ_int
  exact hswap.integral_prod_left.congr
    (.of_forall fun ξ ↦ (pointwise_weighted_integral_upperHalfFourierHat Kpos ξ).symm)

/-- **(3b) Exact Fubini–Plancherel norm-squared identity (`UpperHalfSpaceSobolev`)**. -/
theorem integral_freqWeight_upperHalfFourierHat_eq_norm_sq {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2),
      (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        ∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) = ‖Kpos‖ ^ 2 := by
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let ν₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let L := (weightedFourierIso s γ).toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ := bochnerFubiniComplexL2 μpos ν₂ (L.compLp Kpos)
  have hΨ_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖(Ψ : _ → ℂ) p‖ ^ 2)
      (μpos.prod ν₂) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ)).mp (Lp.memLp Ψ)
  simp_rw [pointwise_weighted_integral_upperHalfFourierHat Kpos]
  rw [← integral_prod_symm _ hΨ_int, ← lp_two_norm_sq_eq_integral Ψ, LinearIsometry.norm_map]
  have hnorm_comp : ‖L.compLp Kpos‖ = ‖Kpos‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (L.compLp Kpos)),
      ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable Kpos)]
    refine eLpNorm_congr_ae ((L.coeFn_compLp Kpos).mono fun y hy ↦ ?_); dsimp only
    rw [hy, ← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal ((weightedFourierIso s γ).norm_map (Kpos y))
  rw [hnorm_comp]

/-- **(3a') Fubini–Plancherel integrability (`LowerHalfSpaceSobolev`)**. -/
theorem integrable_freqWeight_lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2) volume := by
  simp_rw [lowerHalfFourierHat_def]
  exact integrable_freqWeight_upperHalfFourierHat (reflectLowerToUpper Kneg)

/-- **(3b') Exact Fubini–Plancherel norm-squared identity (`LowerHalfSpaceSobolev`)**. -/
theorem integral_freqWeight_lowerHalfFourierHat_eq_norm_sq {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2),
      (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2) = ‖Kneg‖ ^ 2 := by
  simp_rw [lowerHalfFourierHat_def]
  rw [integral_freqWeight_upperHalfFourierHat_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-- Parametric measurability of the Laplace-normal integral against `upperHalfFourierHat Kpos`. -/
@[fun_prop] theorem measurable_integral_exp_mul_upperHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) {μ_fn : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hμ : Measurable μ_fn) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-μ_fn ξ * (y : ℂ)) * upperHalfFourierHat Kpos ξ y := by
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Complex.exp (-μ_fn p.1 * (p.2 : ℂ)) :=
    Complex.continuous_exp.measurable.comp
      ((hμ.neg.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp measurable_snd))
  exact (h1.mul (measurable_uncurry_upperHalfFourierHat Kpos)).stronglyMeasurable
    |>.integral_prod_right'.measurable

/-- Parametric measurability of the Laplace-normal integral against `lowerHalfFourierHat Kneg`. -/
@[fun_prop] theorem measurable_integral_exp_mul_lowerHalfFourierHat {s γ : ℝ} [Fact (0 < γ)]
    (Kneg : LowerHalfSpaceSobolev s γ) {μ_fn : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hμ : Measurable μ_fn) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-μ_fn ξ * (y : ℂ)) * lowerHalfFourierHat Kneg ξ y := by
  simp_rw [lowerHalfFourierHat_def]
  exact measurable_integral_exp_mul_upperHalfFourierHat (reflectLowerToUpper Kneg) hμ

/-! ### 4. Exponential-Laplace Cauchy–Schwarz Estimate & Half-Space Witness -/

private lemma memLp_star_exp_neg_mul_Ioi {μ : ℂ} (hμ : 0 < μ.re) :
    MemLp (fun y : ℝ ↦ star (Complex.exp (-μ * (y : ℂ)))) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) ∧
      (∫ y in Set.Ioi (0 : ℝ), ‖star (Complex.exp (-μ * (y : ℂ)))‖ ^ 2) = (2 * μ.re)⁻¹ := by
  have h2re : -(2 * μ.re) < 0 := by linarith
  have hnorm_sq : ∀ y : ℝ, ‖star (Complex.exp (-μ * (y : ℂ)))‖ ^ 2 =
      Real.exp (-(2 * μ.re) * y) := fun y ↦ by
    rw [norm_star, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; simp [Complex.mul_re]; ring
  have hint_sq : IntegrableOn (fun y : ℝ ↦ ‖star (Complex.exp (-μ * (y : ℂ)))‖ ^ 2)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi h2re 0).congr_fun (fun y _ ↦ (hnorm_sq y).symm) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ star (Complex.exp (-μ * (y : ℂ))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (by fun_prop : Continuous fun y : ℝ ↦ star (Complex.exp (-μ * (y : ℂ)))).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq, ?_⟩
  simp_rw [hnorm_sq]; rw [integral_exp_mul_Ioi h2re 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hμ.ne']

/-- **Exponential-Laplace $L^2(0, \infty)$ integrability**: for any $\mu \in \mathbb{C}$ with
$0 < \mathrm{Re}\,\mu$ and any $g \in L^2(0, \infty)$, $y \mapsto e^{-\mu y} g(y)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_Ioi {μ : ℂ} (hμ : 0 < μ.re) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ)) * g y) (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨he, _⟩ := memLp_star_exp_neg_mul_Ioi hμ
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let Elp : Lp ℂ 2 μpos := he.toLp (fun y ↦ star (Complex.exp (-μ * (y : ℂ))))
  let Glp : Lp ℂ 2 μpos := hg.toLp g
  refine (L2.integrable_inner (𝕜 := ℂ) Elp Glp).congr ?_
  filter_upwards [he.coeFn_toLp, hg.coeFn_toLp] with y hy₁ hy₂
  rw [hy₁, hy₂, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

/-- **Exponential-Laplace Cauchy–Schwarz bound**: for any $\mu \in \mathbb{C}$ with
$0 < \mathrm{Re}\,\mu$ and $g \in L^2(0, \infty)$,
$\left\|\int_0^\infty e^{-\mu y} g(y)\,\mathrm{d}y\right\|^2 \le
(2\,\mathrm{Re}\,\mu)^{-1} \int_0^\infty \|g(y)\|^2\,\mathrm{d}y$. -/
theorem norm_integral_exp_neg_mul_Ioi_sq_le {μ : ℂ} (hμ : 0 < μ.re) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ‖∫ y in Set.Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * g y‖ ^ 2 ≤
      (2 * μ.re)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ‖g y‖ ^ 2 := by
  obtain ⟨he, he_int⟩ := memLp_star_exp_neg_mul_Ioi hμ
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let Elp : Lp ℂ 2 μpos := he.toLp (fun y ↦ star (Complex.exp (-μ * (y : ℂ))))
  let Glp : Lp ℂ 2 μpos := hg.toLp g
  have hint_eq : (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * g y) = ⟪Elp, Glp⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [he.coeFn_toLp, hg.coeFn_toLp] with y hy₁ hy₂
    rw [hy₁, hy₂, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  have hE_sq : ‖Elp‖ ^ 2 = (2 * μ.re)⁻¹ := by
    rw [lp_two_norm_sq_eq_integral, ← he_int]
    exact integral_congr_ae (he.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  have hG_sq : ‖Glp‖ ^ 2 = ∫ y in Set.Ioi (0 : ℝ), ‖g y‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_integral]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  calc ‖∫ y in Set.Ioi (0 : ℝ), Complex.exp (-μ * (y : ℂ)) * g y‖ ^ 2
      = ‖⟪Elp, Glp⟫_ℂ‖ ^ 2 := by rw [hint_eq]
    _ ≤ (‖Elp‖ * ‖Glp‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm Elp Glp) 2
    _ = ‖Elp‖ ^ 2 * ‖Glp‖ ^ 2 := mul_pow _ _ 2
    _ = (2 * μ.re)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ‖g y‖ ^ 2 := by rw [hE_sq, hG_sq]

/-- The open unit interval $(0, 1)$ has finite restricted Lebesgue measure on $(0, \infty)$. -/
theorem restrict_Ioi_Ioo_ne_top :
    ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- Concrete nonzero witness in `UpperHalfSpaceSobolev s γ` supported on $y \in (0, 1)$. -/
def upperHalfSpaceWitness (s γ : ℝ) [Fact (0 < γ)] : UpperHalfSpaceSobolev s γ :=
  MeasureTheory.indicatorConstLp 2 measurableSet_Ioo restrict_Ioi_Ioo_ne_top
    (weightedSobolevWitness s γ)

/-- Definitional unfolding of `upperHalfSpaceWitness`. -/
theorem upperHalfSpaceWitness_def (s γ : ℝ) [Fact (0 < γ)] :
    upperHalfSpaceWitness s γ =
      MeasureTheory.indicatorConstLp 2 measurableSet_Ioo restrict_Ioi_Ioo_ne_top
        (weightedSobolevWitness s γ) := by
  unfold upperHalfSpaceWitness; rfl

/-- `upperHalfSpaceWitness s γ` has strictly positive Bochner norm for every `s : ℝ` and
`0 < γ`. -/
theorem norm_upperHalfSpaceWitness_pos (s γ : ℝ) [Fact (0 < γ)] :
    0 < ‖upperHalfSpaceWitness s γ‖ := by
  rw [upperHalfSpaceWitness_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  have hmeas : ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).real (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
    simp
  rw [hmeas, Real.one_rpow, mul_one]
  exact norm_weightedSobolevWitness_pos s γ

end Papers.arxiv_2504_18303
