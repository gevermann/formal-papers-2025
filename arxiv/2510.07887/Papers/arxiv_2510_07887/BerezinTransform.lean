module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "On the Commutativity of the Berezin Transform", arXiv:2510.07887,
   https://arxiv.org/abs/2510.07887, DOI: https://doi.org/10.1007/s00013-026-02222-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07887.WeightedFock

/-!
# Toeplitz Operators, Berezin Transforms, Moment Series, and Classical Fock Commutativity

Formalizes bounded-symbol Toeplitz operators, operator and function Berezin transforms, radial
exponential test functions, iterated Berezin moment series expansions, and the classical `m = 2`
Gaussian convolution semigroup from Sections 1–2 of Alexander Borichev, Gérard Fantolini, and
El-Hassan Youssfi, *On the Commutativity of the Berezin Transform* (`arXiv:2510.07887`),
under standard Lean axioms:
1. **Weighted Fock Toeplitz operators**: constructs `weightedFockToeplitz α m f` on
   `WeightedFockSpace α m` for `f ∈ L∞(ℂ)`, proves `‖T_f‖ ≤ ‖f‖`, and establishes the integral
   inner-product identity against `weightedFockMeasure α m`.
2. **Operator and function Berezin transforms**: defines `berezinTransformOp`,
   `berezinTransformFun`, and the continuous linear contraction `berezinTransform α m` on `L∞(ℂ)`,
   proves `berezinTransformOp (weightedFockToeplitz α m f) = berezinTransformFun α m f`,
   continuity, contractivity, planar Lebesgue integral and origin formulas, and equivalence between
   `Lp` equality and pointwise equality.
3. **Radial exponential test functions and moment expansions**: defines `radialExpTest`,
   `radialExpLp`, and `berezinMomentIntegral`, proves the Stieltjes moment series for
   `berezinTransformFun α m (radialExpTest m δ)` via Parseval's identity in
   `WeightedFockSpace (α + δ) m`, derives the iterated Berezin series at `0`, the geometric growth
   bound on `berezinMomentIntegral`, and the scaled power-series identities under commutativity at
   `0`.
4. **Classical Fock space `m = 2`**: proves the Gaussian convolution representation of
   `berezinTransformFun α 2`, the semigroup law `B_{α,2} ∘ B_{β,2} = B_{αβ/(α+β),2}`, and
   commutativity `B_{α,2} (B_{β,2} f) = B_{β,2} (B_{α,2} f)` on `L∞(ℂ)`.

## Main declarations
- `Papers.arxiv_2510_07887.memLp_mul_weightedFockSpace`,
  `Papers.arxiv_2510_07887.norm_toLp_mul_weightedFockSpace_le`,
  `Papers.arxiv_2510_07887.weightedFockToeplitz`,
  `Papers.arxiv_2510_07887.norm_weightedFockToeplitz_le`,
  `Papers.arxiv_2510_07887.inner_weightedFockToeplitz`
- `Papers.arxiv_2510_07887.berezinTransformOp`,
  `Papers.arxiv_2510_07887.continuous_berezinTransformOp`,
  `Papers.arxiv_2510_07887.norm_berezinTransformOp_le`,
  `Papers.arxiv_2510_07887.berezinTransformFun`,
  `Papers.arxiv_2510_07887.berezinTransformOp_weightedFockToeplitz`,
  `Papers.arxiv_2510_07887.berezinTransformFun_congr_ae`,
  `Papers.arxiv_2510_07887.berezinTransformFun_eq_volume_integral`,
  `Papers.arxiv_2510_07887.berezinTransformFun_zero_weightedFockMeasure`,
  `Papers.arxiv_2510_07887.berezinTransformFun_zero`,
  `Papers.arxiv_2510_07887.continuous_berezinTransformFun`,
  `Papers.arxiv_2510_07887.norm_berezinTransformFun_le`,
  `Papers.arxiv_2510_07887.memLp_berezinTransformFun`,
  `Papers.arxiv_2510_07887.berezinTransformFun_const`,
  `Papers.arxiv_2510_07887.berezinTransform`,
  `Papers.arxiv_2510_07887.coeFn_berezinTransform`,
  `Papers.arxiv_2510_07887.norm_berezinTransform_le`,
  `Papers.arxiv_2510_07887.berezinTransformFun_berezinTransform`,
  `Papers.arxiv_2510_07887.berezinTransform_eq_iff_berezinTransformFun_eq`,
  `Papers.arxiv_2510_07887.berezinTransform_comm_iff_berezinTransformFun_comm`
- `Papers.arxiv_2510_07887.radialExpTest`, `Papers.arxiv_2510_07887.memLp_radialExpTest`,
  `Papers.arxiv_2510_07887.radialExpLp`, `Papers.arxiv_2510_07887.coeFn_radialExpLp`,
  `Papers.arxiv_2510_07887.berezinTransformFun_radialExpLp`,
  `Papers.arxiv_2510_07887.hasSum_integral_norm_stieltjesSeries_sq_mul_exp`,
  `Papers.arxiv_2510_07887.integral_norm_stieltjesSeries_sq_mul_exp`,
  `Papers.arxiv_2510_07887.berezinTransformFun_radialExpTest`,
  `Papers.arxiv_2510_07887.re_berezinTransformFun_radialExpTest`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral`,
  `Papers.arxiv_2510_07887.integrable_rpow_mul_exp_div_stieltjesSeriesReal`,
  `Papers.arxiv_2510_07887.integrable_norm_pow_mul_exp_div_stieltjesSeriesReal`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_pos`,
  `Papers.arxiv_2510_07887.summable_berezinMomentIntegral_mul`,
  `Papers.arxiv_2510_07887.hasSum_berezinTransform_comp_radialExp`,
  `Papers.arxiv_2510_07887.berezinTransformFun_comp_radialExpLp_zero_eq_tsum_integral`,
  `Papers.arxiv_2510_07887.berezinTransformFun_comp_radialExpLp_zero`,
  `Papers.arxiv_2510_07887.exists_berezinMomentIntegral_le`,
  `Papers.arxiv_2510_07887.tsum_berezinMomentIntegral_eq_of_comm_zero`,
  `Papers.arxiv_2510_07887.summable_berezinMomentIntegral_scaled`,
  `Papers.arxiv_2510_07887.tsum_berezinMomentIntegral_pow_succ_eq`,
  `Papers.arxiv_2510_07887.tsum_berezinMomentIntegral_scaled_eq`
- `Papers.arxiv_2510_07887.berezinTransformFun_two`,
  `Papers.arxiv_2510_07887.berezinTransformFun_two_comp`,
  `Papers.arxiv_2510_07887.berezinTransform_two_comp`,
  `Papers.arxiv_2510_07887.berezinTransform_two_comm`

## Source correspondence
From `BFY6.tex`:
- Section 1, lines 169–188, 195: `weightedFockToeplitz`, `berezinTransformOp`,
  `berezinTransformFun`, `berezinTransformOp_weightedFockToeplitz`, `berezinTransform`,
  `norm_berezinTransform_le`, `radialExpTest`, `radialExpLp`, `berezinTransform_two_comm`.
- Section 2, lines 233–329, 508: `berezinTransformFun_eq_volume_integral`,
  `berezinTransformFun_zero`, `berezinTransformFun_radialExpTest`,
  `re_berezinTransformFun_radialExpTest`, `berezinMomentIntegral`,
  `hasSum_berezinTransform_comp_radialExp`,
  `berezinTransformFun_comp_radialExpLp_zero_eq_tsum_integral`,
  `exists_berezinMomentIntegral_le`,
  `berezinTransformFun_comp_radialExpLp_zero`,
  `tsum_berezinMomentIntegral_eq_of_comm_zero`,
  `tsum_berezinMomentIntegral_pow_succ_eq`,
  `tsum_berezinMomentIntegral_scaled_eq`, `berezinTransformFun_two`,
  `berezinTransformFun_two_comp`, `berezinTransform_two_comp`.

## Formalization Notes
None.
-/
public noncomputable section
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate
namespace Papers.arxiv_2510_07887
/-! ### 1. Weighted Fock Toeplitz Operators `weightedFockToeplitz` -/
private lemma ae_norm_Lp_top_le (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    ∀ᵐ w ∂(volume : Measure ℂ), ‖(f : ℂ → ℂ) w‖ ≤ ‖f‖ := by
  have htop : eLpNormEssSup (f : ℂ → ℂ) volume ≠ ∞ := by
    simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] using Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : ℂ → ℂ)) (μ := volume)] with w hw
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← toReal_eNorm]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hw
section Toeplitz
variable {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
private lemma memLp_top_weightedFockMeasure_of_Lp (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    MemLp (f : ℂ → ℂ) ∞ (weightedFockMeasure α m) := by
  rw [memLp_iff, eLpNorm_top_weightedFockMeasure hα.out hm.out]; exact Lp.eLpNorm_lt_top f
private lemma eLpNorm_mul_weightedFockSpace_le (f : Lp ℂ ∞ (volume : Measure ℂ))
    (g : WeightedFockSpace α m) :
    eLpNorm (fun w : ℂ ↦ f w * g w) 2 (weightedFockMeasure α m) ≤
      eLpNorm (f : ℂ → ℂ) ∞ (volume : Measure ℂ) *
        eLpNorm (WeightedFockSpace.toLp α m g) 2 (weightedFockMeasure α m) := by
  have hmul : (fun w : ℂ ↦ f w * g w) = (f : ℂ → ℂ) • (g : ℂ → ℂ) := rfl
  calc eLpNorm (fun w : ℂ ↦ f w * g w) 2 (weightedFockMeasure α m)
      ≤ eLpNorm (f : ℂ → ℂ) ∞ (weightedFockMeasure α m) *
          eLpNorm (g : ℂ → ℂ) 2 (weightedFockMeasure α m) := by
        rw [hmul]; exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 zero_lt_two
    _ = eLpNorm (f : ℂ → ℂ) ∞ (volume : Measure ℂ) *
          eLpNorm (WeightedFockSpace.toLp α m g) 2 (weightedFockMeasure α m) := by
        rw [eLpNorm_top_weightedFockMeasure hα.out hm.out, eLpNorm_congr_ae g.coeFn_ae_eq.symm]
/-- For `f ∈ L∞(ℂ)` and `g ∈ WeightedFockSpace α m`, `w ↦ f w * g w` lies in
`L²(weightedFockMeasure α m)`. -/
theorem memLp_mul_weightedFockSpace (f : Lp ℂ ∞ (volume : Measure ℂ))
    (g : WeightedFockSpace α m) : MemLp (fun w : ℂ ↦ f w * g w) 2 (weightedFockMeasure α m) :=
  (eLpNorm_mul_weightedFockSpace_le f g).trans_lt
    (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top _))
/-- `L²(weightedFockMeasure α m)` norm bound `‖toLp (f * g)‖ ≤ ‖f‖ * ‖g‖` for `f ∈ L∞(ℂ)` and
`g ∈ WeightedFockSpace α m`. -/
theorem norm_toLp_mul_weightedFockSpace_le (f : Lp ℂ ∞ (volume : Measure ℂ))
    (g : WeightedFockSpace α m) :
    ‖(memLp_mul_weightedFockSpace f g).toLp (fun w : ℂ ↦ f w * g w)‖ ≤ ‖f‖ * ‖g‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← WeightedFockSpace.norm_toLp α m g, Lp.norm_def,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top _))
    (eLpNorm_mul_weightedFockSpace_le f g)
end Toeplitz
/-- The Toeplitz operator `T_f : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m` with bounded
symbol `f ∈ L∞(ℂ)`, defined by `T_f g = P_+(f g)`. -/
def weightedFockToeplitz (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)]
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        weightedFockProjection α m ((memLp_mul_weightedFockSpace f g).toLp (fun w ↦ f w * g w))
      map_add' := fun g₁ g₂ ↦ by
        rw [← map_add]; congr 1; ext1
        filter_upwards [(memLp_mul_weightedFockSpace f (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_weightedFockSpace f g₁).toLp (fun w ↦ f w * g₁ w))
            ((memLp_mul_weightedFockSpace f g₂).toLp (fun w ↦ f w * g₂ w)),
          (memLp_mul_weightedFockSpace f g₁).coeFn_toLp,
          (memLp_mul_weightedFockSpace f g₂).coeFn_toLp] with w h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, RKHS.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; ext1
        filter_upwards [(memLp_mul_weightedFockSpace f (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_weightedFockSpace f g).toLp (fun w ↦ f w * g w)),
          (memLp_mul_weightedFockSpace f g).coeFn_toLp] with w hcg hsm hg
        rw [hcg, hsm, Pi.smul_apply, hg, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
    ‖f‖ fun g ↦ (norm_weightedFockProjection_le _).trans (norm_toLp_mul_weightedFockSpace_le f g)
section ToeplitzAPI
variable {α m : ℝ} [Fact (0 < α)] [Fact (0 < m)]
/-- Definitional action of `weightedFockToeplitz`. -/
theorem weightedFockToeplitz_def (f : Lp ℂ ∞ (volume : Measure ℂ)) (g : WeightedFockSpace α m) :
    weightedFockToeplitz α m f g = weightedFockProjection α m
      ((memLp_mul_weightedFockSpace f g).toLp (fun w ↦ f w * g w)) := by rfl
/-- Pointwise evaluation of `weightedFockToeplitz` on `g : WeightedFockSpace α m`. -/
theorem weightedFockToeplitz_apply (f : Lp ℂ ∞ (volume : Measure ℂ)) (g : WeightedFockSpace α m) :
    weightedFockToeplitz α m f g = weightedFockProjection α m
      ((memLp_mul_weightedFockSpace f g).toLp (fun w ↦ f w * g w)) := by rfl
/-- Operator-norm bound `‖weightedFockToeplitz α m f‖ ≤ ‖f‖` for `f ∈ L∞(ℂ)`. -/
theorem norm_weightedFockToeplitz_le (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    ‖weightedFockToeplitz α m f‖ ≤ ‖f‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
/-- Inner-product formula for `weightedFockToeplitz α m f` against `weightedFockMeasure α m`. -/
theorem inner_weightedFockToeplitz (f : Lp ℂ ∞ (volume : Measure ℂ))
    (g h : WeightedFockSpace α m) : ⟪g, weightedFockToeplitz α m f h⟫_ℂ =
      ∫ w : ℂ, f w * (conj (g w) * h w) ∂weightedFockMeasure α m := by
  rw [weightedFockToeplitz_def, inner_weightedFockProjection_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_ae_eq, (memLp_mul_weightedFockSpace f h).coeFn_toLp] with w hg hfh
  rw [RCLike.inner_apply, hg, hfh]; ring
end ToeplitzAPI
/-! ### 2. Operator and Function Berezin Transforms -/
/-- The Berezin transform of a bounded linear operator `T` on `WeightedFockSpace α m`, given by
`⟪K_{α,m}(·, z), T (K_{α,m}(·, z))⟫_ℂ / K_{α,m}(z, z)`. -/
def berezinTransformOp (α m : ℝ) [Fact (0 < α)] [Fact (0 < m)]
    (T : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m) (z : ℂ) : ℂ :=
  ⟪weightedFockKernel α m z, T (weightedFockKernel α m z)⟫_ℂ / weightedFockKernel α m z z
section BerezinOpAPI
variable {α m : ℝ} [hα : Fact (0 < α)] [hm : Fact (0 < m)]
/-- Definitional equation for `berezinTransformOp`. -/
theorem berezinTransformOp_def (T : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m) (z : ℂ) :
    berezinTransformOp α m T z = ⟪weightedFockKernel α m z, T (weightedFockKernel α m z)⟫_ℂ /
      weightedFockKernel α m z z := by rfl
/-- Continuity of `berezinTransformOp α m T` on `ℂ` for any bounded operator `T`. -/
@[fun_prop] theorem continuous_berezinTransformOp
    (T : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m) :
    Continuous (berezinTransformOp α m T) := by
  have hnum : Continuous fun z : ℂ ↦ ⟪weightedFockKernel α m z, T (weightedFockKernel α m z)⟫_ℂ :=
    continuous_inner.comp (continuous_weightedFockKernel.prodMk
      (T.continuous.comp continuous_weightedFockKernel))
  have hden : Continuous fun z : ℂ ↦ weightedFockKernel α m z z := by
    rw [funext weightedFockKernel_diag]
    have hc := (contDiff_stieltjesSeriesReal hα.out hm.out).continuous; fun_prop
  refine hnum.div hden fun z ↦ ?_; rw [weightedFockKernel_diag]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm.out))
    (stieltjesSeriesReal_pos hα.out hm.out (sq_nonneg ‖z‖))).ne'
/-- Pointwise bound `‖berezinTransformOp α m T z‖ ≤ ‖T‖` for any bounded operator `T`. -/
theorem norm_berezinTransformOp_le (T : WeightedFockSpace α m →L[ℂ] WeightedFockSpace α m)
    (z : ℂ) : ‖berezinTransformOp α m T z‖ ≤ ‖T‖ := by
  let k := weightedFockKernel α m z
  have hk_pos : 0 < ‖k‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (weightedFockKernel_ne_zero z))
  have hk_diag : ‖weightedFockKernel α m z z‖ = ‖k‖ ^ 2 := by
    rw [weightedFockKernel_diag, ← norm_weightedFockKernel_sq, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖k‖)]
  rw [berezinTransformOp_def, norm_div, hk_diag, div_le_iff₀ hk_pos]
  calc ‖⟪k, T k⟫_ℂ‖ ≤ ‖k‖ * ‖T k‖ := norm_inner_le_norm k (T k)
    _ ≤ ‖k‖ * (‖T‖ * ‖k‖) := mul_le_mul_of_nonneg_left (T.le_opNorm k) (norm_nonneg k)
    _ = ‖T‖ * ‖k‖ ^ 2 := by ring
end BerezinOpAPI
/-- The Berezin transform `(B_{α,m} f)(z)` of `f : ℂ → ℂ` against `weightedFockMeasure α m`. -/
def berezinTransformFun (α m : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w : ℂ, f w * ((‖(Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (w * conj z)‖ ^ 2 /
    (Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2)) : ℝ) : ℂ) ∂weightedFockMeasure α m
/-- Definitional equation for `berezinTransformFun`. -/
theorem berezinTransformFun_def (α m : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    berezinTransformFun α m f z = ∫ w : ℂ, f w *
      ((‖(Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (w * conj z)‖ ^ 2 /
        (Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2)) : ℝ) : ℂ)
      ∂weightedFockMeasure α m := by rfl
/-- Operator and function Berezin transforms agree on `weightedFockToeplitz α m f`. -/
theorem berezinTransformOp_weightedFockToeplitz {α m : ℝ} [Fact (0 < α)] [Fact (0 < m)]
    (f : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) :
    berezinTransformOp α m (weightedFockToeplitz α m f) z = berezinTransformFun α m f z := by
  rw [berezinTransformOp_def, inner_weightedFockToeplitz, ← integral_div, berezinTransformFun_def]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  rw [Complex.conj_mul', weightedFockKernel_apply, weightedFockKernel_diag, ← Complex.ofReal_pow,
    mul_div_assoc, ← Complex.ofReal_div]
/-- `volume`-a.e. congruence of `berezinTransformFun α m` (`0 < α`, `0 < m`). -/
theorem berezinTransformFun_congr_ae {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {f₁ f₂ : ℂ → ℂ}
    (h : f₁ =ᵐ[volume] f₂) (z : ℂ) :
    berezinTransformFun α m f₁ z = berezinTransformFun α m f₂ z := by
  rw [berezinTransformFun_def, berezinTransformFun_def]; refine integral_congr_ae ?_
  filter_upwards [(ae_weightedFockMeasure_iff hα hm).mpr h] with w hw; rw [hw]
/-- Planar Lebesgue `volume` integral formula for `berezinTransformFun α m f z` (`0 < α, m`). -/
theorem berezinTransformFun_eq_volume_integral {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (f : ℂ → ℂ)
    (z : ℂ) : berezinTransformFun α m f z =
      ((m * α ^ (2 / m) / (2 * π * stieltjesSeriesReal α m (‖z‖ ^ 2)) : ℝ) : ℂ) *
        ∫ w : ℂ, f w *
          ((‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) : ℝ) : ℂ) := by
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  have hS : 0 < stieltjesSeriesReal α m (‖z‖ ^ 2) := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)
  rw [berezinTransformFun_def, integral_weightedFockMeasure hα hm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hconj : ‖stieltjesSeries α m (w * conj z)‖ = ‖stieltjesSeries α m (z * conj w)‖ := by
    rw [show w * conj z = conj (z * conj w) by simp [mul_comm], stieltjesSeries_conj,
      RCLike.norm_conj]
  dsimp only; rw [weightedFockDensityReal_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hG.le, hconj, mul_pow]
  push_cast; field_simp [hG.ne', hS.ne', Real.pi_pos.ne']
/-- Origin identity `berezinTransformFun α m f 0 = ∫ w, f w ∂weightedFockMeasure α m` (`0 < m`). -/
theorem berezinTransformFun_zero_weightedFockMeasure (α : ℝ) {m : ℝ} (hm : 0 < m) (f : ℂ → ℂ) :
    berezinTransformFun α m f 0 = ∫ w : ℂ, f w ∂weightedFockMeasure α m := by
  have hG : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)).ne'
  rw [berezinTransformFun_def]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); simp [hG]
/-- Origin evaluation of `berezinTransformFun α m f 0` against planar `volume` (`0 < α, m`). -/
theorem berezinTransformFun_zero {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (f : ℂ → ℂ) :
    berezinTransformFun α m f 0 = ((m * α ^ (2 / m) / (2 * π * Real.Gamma (2 / m)) : ℝ) : ℂ) *
      ∫ w : ℂ, f w * (Real.exp (-α * ‖w‖ ^ m) : ℂ) := by
  rw [berezinTransformFun_zero_weightedFockMeasure α hm, integral_weightedFockMeasure hα hm,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  rw [weightedFockDensityReal_apply, Complex.real_smul, Complex.ofReal_mul]; ring
/-- Continuity of `berezinTransformFun α m f` on `ℂ` for `f ∈ L∞(ℂ)` (`0 < α, m`). -/
@[fun_prop] theorem continuous_berezinTransformFun {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : Continuous (berezinTransformFun α m f) := by
  have hαF : Fact (0 < α) := ⟨hα⟩; have hmF : Fact (0 < m) := ⟨hm⟩
  rw [← funext (berezinTransformOp_weightedFockToeplitz (α := α) (m := m) f)]
  exact continuous_berezinTransformOp (weightedFockToeplitz α m f)
/-- Pointwise contractivity `‖berezinTransformFun α m f z‖ ≤ ‖f‖` for `f ∈ L∞(ℂ)` (`0 < α, m`). -/
theorem norm_berezinTransformFun_le {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) : ‖berezinTransformFun α m f z‖ ≤ ‖f‖ := by
  have hαF : Fact (0 < α) := ⟨hα⟩; have hmF : Fact (0 < m) := ⟨hm⟩
  rw [← berezinTransformOp_weightedFockToeplitz (α := α) (m := m) f z]
  exact (norm_berezinTransformOp_le _ z).trans (norm_weightedFockToeplitz_le f)
/-- For `0 < α, m` and `f ∈ L∞(ℂ)`, `berezinTransformFun α m f` lies in `MemLp · ∞ volume`. -/
theorem memLp_berezinTransformFun {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    MemLp (berezinTransformFun α m f) ∞ (volume : Measure ℂ) :=
  memLp_top_of_bound (continuous_berezinTransformFun hα hm f).aestronglyMeasurable ‖f‖
    (ae_of_all _ (norm_berezinTransformFun_le hα hm f))
/-- Constant preservation `berezinTransformFun α m (fun _ ↦ c) z = c` (`0 < α`, `0 < m`). -/
@[simp] theorem berezinTransformFun_const {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (c : ℂ) (z : ℂ) :
    berezinTransformFun α m (fun _ ↦ c) z = c := by
  have hαF : Fact (0 < α) := ⟨hα⟩; have hmF : Fact (0 < m) := ⟨hm⟩
  have hk := (weightedFockKernel α m z).norm_sq_eq_integral; rw [norm_weightedFockKernel_sq] at hk
  have hpos : 0 < Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2) :=
    mul_pos (Real.Gamma_pos_of_pos (div_pos zero_lt_two hm))
      (stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖))
  rw [berezinTransformFun_def, integral_const_mul]
  have hint : (∫ w : ℂ, ((‖(Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (w * conj z)‖ ^ 2 /
      (Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2)) : ℝ) : ℂ)
      ∂weightedFockMeasure α m) = 1 := by
    simp_rw [← weightedFockKernel_apply (α := α) (m := m) z, ← RCLike.ofReal_eq_complex_ofReal]
    rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_div, ← hk, div_self hpos.ne',
      Complex.ofReal_one]
  rw [hint, mul_one]
private lemma norm_toLp_berezinTransformFun_le {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    ‖(memLp_berezinTransformFun hα hm f).toLp (berezinTransformFun α m f)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  have heLp : eLpNorm (berezinTransformFun α m f) ∞ (volume : Measure ℂ) ≤ ENNReal.ofReal ‖f‖ := by
    rw [eLpNorm_exponent_top (continuous_berezinTransformFun hα hm f).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ (norm_berezinTransformFun_le hα hm f))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (by rw [ENNReal.toReal_ofReal (norm_nonneg f), Lp.norm_def])
private lemma berezinTransformFun_Lp_add {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f g : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) : berezinTransformFun α m (⇑(f + g)) z =
      berezinTransformFun α m f z + berezinTransformFun α m g z := by
  have hαF : Fact (0 < α) := ⟨hα⟩; have hmF : Fact (0 < m) := ⟨hm⟩
  rw [berezinTransformFun_congr_ae hα hm (Lp.coeFn_add f g) z, berezinTransformFun_def,
    berezinTransformFun_def, berezinTransformFun_def]
  have hint_k := (weightedFockKernel α m z).integrable_norm_sq
  simp_rw [weightedFockKernel_apply] at hint_k
  have hint_ker : Integrable (fun w : ℂ ↦
      ((‖(Real.Gamma (2 / m) : ℂ) * stieltjesSeries α m (w * conj z)‖ ^ 2 /
        (Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2)) : ℝ) : ℂ))
      (weightedFockMeasure α m) := (hint_k.div_const _).ofReal
  have hf_bdd := (ae_weightedFockMeasure_iff hα hm).mpr (ae_norm_Lp_top_le f)
  have hg_bdd := (ae_weightedFockMeasure_iff hα hm).mpr (ae_norm_Lp_top_le g)
  have hf_meas := (memLp_top_weightedFockMeasure_of_Lp (α := α) (m := m) f).aestronglyMeasurable
  have hg_meas := (memLp_top_weightedFockMeasure_of_Lp (α := α) (m := m) g).aestronglyMeasurable
  rw [← integral_add (hint_ker.bdd_mul hf_meas hf_bdd) (hint_ker.bdd_mul hg_meas hg_bdd)]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [Pi.add_apply]; ring)
private lemma berezinTransformFun_Lp_smul {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (c : ℂ)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) :
    berezinTransformFun α m (⇑(c • f)) z = c * berezinTransformFun α m f z := by
  rw [berezinTransformFun_congr_ae hα hm (Lp.coeFn_smul c f) z, berezinTransformFun_def,
    berezinTransformFun_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by
    dsimp only [Pi.smul_apply]; rw [smul_eq_mul, mul_assoc])
/-- Continuous linear Berezin transform `B_{α,m} : Lp ℂ ∞ volume →L[ℂ] Lp ℂ ∞ volume` (`0` outside
`0 < α ∧ 0 < m`). -/
def berezinTransform (α m : ℝ) :
    Lp ℂ ∞ (volume : Measure ℂ) →L[ℂ] Lp ℂ ∞ (volume : Measure ℂ) := by
  classical
  exact if h : 0 < α ∧ 0 < m then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (memLp_berezinTransformFun h.1 h.2 f).toLp (berezinTransformFun α m f)
        map_add' := fun f g ↦ by
          ext1; filter_upwards [(memLp_berezinTransformFun h.1 h.2 (f + g)).coeFn_toLp,
            Lp.coeFn_add ((memLp_berezinTransformFun h.1 h.2 f).toLp (berezinTransformFun α m f))
              ((memLp_berezinTransformFun h.1 h.2 g).toLp (berezinTransformFun α m g)),
            (memLp_berezinTransformFun h.1 h.2 f).coeFn_toLp,
            (memLp_berezinTransformFun h.1 h.2 g).coeFn_toLp] with z hfg hadd hf hg
          rw [hfg, hadd, Pi.add_apply, hf, hg, berezinTransformFun_Lp_add h.1 h.2 f g z]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply]; ext1
          filter_upwards [(memLp_berezinTransformFun h.1 h.2 (c • f)).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_berezinTransformFun h.1 h.2 f).toLp
              (berezinTransformFun α m f)),
            (memLp_berezinTransformFun h.1 h.2 f).coeFn_toLp] with z hcf hsm hf
          rw [hcf, hsm, Pi.smul_apply, hf, smul_eq_mul,
            berezinTransformFun_Lp_smul h.1 h.2 c f z] }
      1 (norm_toLp_berezinTransformFun_le h.1 h.2)
  else 0
/-- Definitional action of `berezinTransform` on `f : Lp ℂ ∞ (volume : Measure ℂ)`. -/
theorem berezinTransform_def (α m : ℝ) (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    berezinTransform α m f = by
      classical
      exact if h : 0 < α ∧ 0 < m then
        (memLp_berezinTransformFun h.1 h.2 f).toLp (berezinTransformFun α m f) else 0 := by
  classical
  by_cases h : 0 < α ∧ 0 < m <;> simp [berezinTransform, h]
/-- Evaluation of `berezinTransform α m f` when `0 < α` and `0 < m`. -/
theorem berezinTransform_apply_of_pos {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : berezinTransform α m f =
      (memLp_berezinTransformFun hα hm f).toLp (berezinTransformFun α m f) := by
  classical
  have h : 0 < α ∧ 0 < m := ⟨hα, hm⟩
  rw [berezinTransform_def, dite_eq_left_of_eq_true (eq_true h)]
/-- Vanishing of `berezinTransform α m` outside `0 < α ∧ 0 < m`. -/
theorem berezinTransform_of_not_pos {α m : ℝ} (h : ¬ (0 < α ∧ 0 < m)) :
    berezinTransform α m = 0 := by
  classical
  simp [berezinTransform, h]
/-- Almost-everywhere agreement `(berezinTransform α m f : ℂ → ℂ) =ᵐ[volume]
berezinTransformFun α m f` for `0 < α` and `0 < m`. -/
theorem coeFn_berezinTransform {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    (berezinTransform α m f : ℂ → ℂ) =ᵐ[volume] berezinTransformFun α m f := by
  rw [berezinTransform_apply_of_pos hα hm]; exact (memLp_berezinTransformFun hα hm f).coeFn_toLp
/-- Operator-norm contractivity `‖berezinTransform α m‖ ≤ 1` for `0 < α` and `0 < m`. -/
theorem norm_berezinTransform_le {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    ‖berezinTransform α m‖ ≤ 1 := by
  classical
  have h : 0 < α ∧ 0 < m := ⟨hα, hm⟩
  rw [berezinTransform, dite_eq_left_of_eq_true (eq_true h)]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Norm bound `‖berezinTransform α m f‖ ≤ ‖f‖` on `L∞(ℂ)` (`0 < α`, `0 < m`). -/
theorem norm_berezinTransform_apply_le {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : ‖berezinTransform α m f‖ ≤ ‖f‖ :=
  ((berezinTransform α m).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (norm_berezinTransform_le hα hm) (norm_nonneg f)).trans_eq
      (one_mul ‖f‖))
/-- Composition identity `berezinTransformFun α m (berezinTransform β m f) z =
berezinTransformFun α m (berezinTransformFun β m f) z` (`0 < α`, `0 < β`, `0 < m`). -/
theorem berezinTransformFun_berezinTransform {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) :
    berezinTransformFun α m (berezinTransform β m f) z =
      berezinTransformFun α m (berezinTransformFun β m f) z :=
  berezinTransformFun_congr_ae hα hm (coeFn_berezinTransform hβ hm f) z
/-- Equivalence between `Lp ℂ ∞` equality and pointwise equality of `berezinTransformFun`. -/
theorem berezinTransform_eq_iff_berezinTransformFun_eq {α₁ m₁ α₂ m₂ : ℝ} (hα₁ : 0 < α₁)
    (hm₁ : 0 < m₁) (hα₂ : 0 < α₂) (hm₂ : 0 < m₂) (f g : Lp ℂ ∞ (volume : Measure ℂ)) :
    berezinTransform α₁ m₁ f = berezinTransform α₂ m₂ g ↔
      ∀ z : ℂ, berezinTransformFun α₁ m₁ f z = berezinTransformFun α₂ m₂ g z := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · have hae : berezinTransformFun α₁ m₁ f =ᵐ[volume] berezinTransformFun α₂ m₂ g :=
      (coeFn_berezinTransform hα₁ hm₁ f).symm.trans
        (EventuallyEq.trans (by rw [h]) (coeFn_berezinTransform hα₂ hm₂ g))
    exact congrFun (Measure.eq_of_ae_eq hae (continuous_berezinTransformFun hα₁ hm₁ f)
      (continuous_berezinTransformFun hα₂ hm₂ g)) z
  · rw [Lp.ext_iff]; exact (coeFn_berezinTransform hα₁ hm₁ f).trans
      (EventuallyEq.trans (ae_of_all _ h) (coeFn_berezinTransform hα₂ hm₂ g).symm)
/-- Equivalence between `L∞(ℂ)` commutativity and pointwise commutativity of `B_{α,m}, B_{β,m}`. -/
theorem berezinTransform_comm_iff_berezinTransformFun_comm {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : 0 < m) (f : Lp ℂ ∞ (volume : Measure ℂ)) :
    berezinTransform α m (berezinTransform β m f) =
        berezinTransform β m (berezinTransform α m f) ↔
      ∀ z : ℂ, berezinTransformFun α m (berezinTransform β m f) z =
        berezinTransformFun β m (berezinTransform α m f) z :=
  berezinTransform_eq_iff_berezinTransformFun_eq hα hm hβ hm _ _
/-! ### 3. Radial Exponential Test Functions and Moment Expansions -/
/-- Radial exponential test function `f_δ(z) = exp (-δ * ‖z‖ ^ m)` on `ℂ`. -/
def radialExpTest (m δ : ℝ) (z : ℂ) : ℂ := Real.exp (-δ * ‖z‖ ^ m)
/-- Definitional equation for `radialExpTest`. -/
theorem radialExpTest_def (m δ : ℝ) :
    radialExpTest m δ = fun z : ℂ ↦ (Real.exp (-δ * ‖z‖ ^ m) : ℂ) := by rfl
@[simp, grind =] theorem radialExpTest_apply (m δ : ℝ) (z : ℂ) :
    radialExpTest m δ z = (Real.exp (-δ * ‖z‖ ^ m) : ℂ) := by rfl
private lemma measurable_radialExpTest (m δ : ℝ) : Measurable (radialExpTest m δ) := by
  rw [radialExpTest_def]; fun_prop
private lemma norm_radialExpTest_le_one {m δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) :
    ‖radialExpTest m δ z‖ ≤ 1 := by
  rw [radialExpTest_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (Real.rpow_nonneg (norm_nonneg z) m)
/-- For `0 ≤ δ`, `radialExpTest m δ` belongs to `MemLp · ∞ (volume : Measure ℂ)`. -/
theorem memLp_radialExpTest {m δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (radialExpTest m δ) ∞ (volume : Measure ℂ) :=
  memLp_top_of_bound (measurable_radialExpTest m δ).aestronglyMeasurable 1
    (ae_of_all _ (norm_radialExpTest_le_one hδ))
/-- `L∞(ℂ)` class of the radial exponential test function `radialExpTest m δ` (`0` for `δ < 0`). -/
def radialExpLp (m δ : ℝ) : Lp ℂ ∞ (volume : Measure ℂ) := by
  classical
  exact if hδ : 0 ≤ δ then (memLp_radialExpTest hδ).toLp (radialExpTest m δ) else 0
/-- Definitional equation for `radialExpLp`. -/
theorem radialExpLp_def (m δ : ℝ) : radialExpLp m δ = by
    classical
    exact if hδ : 0 ≤ δ then
      (memLp_radialExpTest hδ).toLp (radialExpTest m δ) else 0 := by rw [radialExpLp]
/-- Evaluation of `radialExpLp m δ` when `0 ≤ δ`. -/
theorem radialExpLp_of_nonneg {m δ : ℝ} (hδ : 0 ≤ δ) :
    radialExpLp m δ = (memLp_radialExpTest hδ).toLp (radialExpTest m δ) := by
  classical
  rw [radialExpLp_def, dite_eq_left_of_eq_true (eq_true hδ)]
/-- Vanishing of `radialExpLp m δ` for `δ < 0`. -/
theorem radialExpLp_of_neg {m δ : ℝ} (hδ : δ < 0) : radialExpLp m δ = 0 := by
  classical
  simp [radialExpLp_def, not_le.mpr hδ]
/-- `volume`-a.e. agreement `(radialExpLp m δ : ℂ → ℂ) =ᵐ[volume] radialExpTest m δ` (`0 ≤ δ`). -/
theorem coeFn_radialExpLp {m δ : ℝ} (hδ : 0 ≤ δ) :
    (radialExpLp m δ : ℂ → ℂ) =ᵐ[volume] radialExpTest m δ := by
  rw [radialExpLp_of_nonneg hδ]; exact (memLp_radialExpTest hδ).coeFn_toLp
/-- Agreement of `berezinTransformFun α m` on `radialExpLp m δ` and `radialExpTest m δ`. -/
theorem berezinTransformFun_radialExpLp {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    (z : ℂ) : berezinTransformFun α m (radialExpLp m δ) z =
      berezinTransformFun α m (radialExpTest m δ) z :=
  berezinTransformFun_congr_ae hα hm (coeFn_radialExpLp hδ) z
private lemma stieltjesMoment_div_stieltjesMoment {γ α m : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hm : 0 < m) (n : ℕ) : stieltjesMoment γ m n / stieltjesMoment α m n =
      ((α / γ) ^ (2 / m)) ^ n := by
  have hGn : 0 < Real.Gamma (2 * ((n : ℝ) + 1) / m) := Real.Gamma_pos_of_pos (by positivity)
  rw [stieltjesMoment_def, stieltjesMoment_def, mul_div_mul_right _ _ hGn.ne',
    show -2 * (n : ℝ) / m = -(2 / m * (n : ℝ)) by ring, Real.rpow_neg hγ.le, Real.rpow_neg hα.le,
    inv_div_inv, ← Real.div_rpow hα.le hγ.le, Real.rpow_mul (div_nonneg hα.le hγ.le),
    Real.rpow_natCast]
private lemma stieltjesMoment_div_Gamma_eq_volume_integral {γ m : ℝ} (hγ : 0 < γ) (hm : 0 < m)
    (n : ℕ) : stieltjesMoment γ m n / Real.Gamma (2 / m) =
      (m * γ ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
        ∫ w : ℂ, ‖w‖ ^ (2 * n) * Real.exp (-γ * ‖w‖ ^ m) := by
  have hc := integral_conj_pow_mul_pow_weightedFockMeasure hγ hm n n
  simp only [↓reduceIte] at hc; rw [integral_weightedFockMeasure hγ hm] at hc
  have heq : (fun w : ℂ ↦ weightedFockDensityReal γ m w • (conj w ^ n * w ^ n)) =
      fun w : ℂ ↦ RCLike.ofReal ((m * γ ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
        (‖w‖ ^ (2 * n) * Real.exp (-γ * ‖w‖ ^ m))) := by
    ext w; rw [RCLike.ofReal_eq_complex_ofReal, weightedFockDensityReal_apply, Complex.real_smul,
      ← mul_pow, Complex.conj_mul', ← pow_mul, mul_comm 2 n]; push_cast; ring
  rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal] at hc
  exact (Complex.ofReal_injective hc).symm.trans (by rw [integral_const_mul])
/-- Radial Parseval `HasSum` for `∫ w, ‖S_{α,m}(z * conj w)‖² * exp (-(α + δ) ‖w‖^m)`. -/
theorem hasSum_integral_norm_stieltjesSeries_sq_mul_exp {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hδ : 0 ≤ δ) (z : ℂ) : HasSum (fun n : ℕ ↦ ‖z‖ ^ (2 * n) *
      ∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) * Real.exp (-(α + δ) * ‖w‖ ^ m))
      (∫ w : ℂ, ‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-(α + δ) * ‖w‖ ^ m)) := by
  let γ : ℝ := α + δ; have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hγF : Fact (0 < γ) := ⟨hγ⟩; have hmF : Fact (0 < m) := ⟨hm⟩
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  have hsα := stieltjesMoment_pos hα hm; have hsγ := stieltjesMoment_pos hγ hm
  let c : ℕ → ℂ := fun n ↦ ((Real.sqrt (stieltjesMoment γ m n / Real.Gamma (2 / m)) : ℝ) : ℂ) *
    (conj z ^ n / (stieltjesMoment α m n : ℂ))
  have hcn_sq : ∀ n : ℕ, ‖c n‖ ^ 2 = (stieltjesMoment γ m n / Real.Gamma (2 / m)) *
      (‖z‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) := fun n ↦ by
    dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_div, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hsα n).le,
      mul_pow, Real.sq_sqrt (div_nonneg (hsγ n).le hG.le), div_pow, ← pow_mul, mul_comm n 2]
  have hc_mem : Memℓp c 2 := by
    apply memℓp_gen; rw [ENNReal.toReal_ofNat]
    refine ((summable_stieltjesSeriesReal_term hα hm
      ((α / γ) ^ (2 / m) * ‖z‖ ^ 2)).mul_left (Real.Gamma (2 / m))⁻¹).congr fun n ↦ ?_
    rw [Real.rpow_two, hcn_sq n]
    have hr := (div_eq_iff (hsα n).ne').mp (stieltjesMoment_div_stieltjesMoment hγ hα hm n)
    rw [hr, mul_pow, ← pow_mul, mul_comm 2 n]; field_simp [(hsα n).ne', hG.ne']
  let cf : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, hc_mem⟩
  let H : WeightedFockSpace γ m := (weightedFockMonomialBasis γ m).repr.symm cf
  have hH_apply : ∀ w : ℂ, H w = stieltjesSeries α m (w * conj z) := fun w ↦ by
    have hev := (RKHS.eval (WeightedFockSpace γ m) w).hasSum
      ((weightedFockMonomialBasis γ m).hasSum_repr_symm cf); rw [RKHS.eval_apply] at hev
    refine hev.unique ((hasSum_stieltjesSeries hα hm (w * conj z)).congr_fun fun n ↦ ?_)
    have hsγn := hsγ n
    rw [RKHS.eval_apply, coe_weightedFockMonomialBasis, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      weightedFockMonomial_apply]; dsimp only [cf, c]
    have hsqrt_mul : Real.sqrt (stieltjesMoment γ m n / Real.Gamma (2 / m)) *
        Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment γ m n) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hsγn.le hG.le), div_mul_div_cancel₀ hG.ne',
        div_self hsγn.ne', Real.sqrt_one]
    have h1 : (((Real.sqrt (stieltjesMoment γ m n / Real.Gamma (2 / m)) : ℝ) : ℂ) *
        (conj z ^ n / (stieltjesMoment α m n : ℂ))) *
        (((Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment γ m n) : ℝ) : ℂ) * w ^ n) =
        (((Real.sqrt (stieltjesMoment γ m n / Real.Gamma (2 / m)) *
          Real.sqrt (Real.Gamma (2 / m) / stieltjesMoment γ m n) : ℝ) : ℂ)) *
          ((w * conj z) ^ n / (stieltjesMoment α m n : ℂ)) := by push_cast; rw [mul_pow]; ring
    rw [h1, hsqrt_mul, Complex.ofReal_one, one_mul]
  let K : ℝ := m * γ ^ (2 / m) / (2 * π * Real.Gamma (2 / m))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hH_norm : ‖H‖ ^ 2 =
      K * ∫ w : ℂ, ‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-γ * ‖w‖ ^ m) := by
    rw [H.norm_sq_eq_integral, integral_weightedFockMeasure hγ hm]
    simp_rw [hH_apply, weightedFockDensityReal_apply, smul_eq_mul]
    have hconj : ∀ w : ℂ, ‖stieltjesSeries α m (w * conj z)‖ =
        ‖stieltjesSeries α m (z * conj w)‖ := fun w ↦ by
      rw [show w * conj z = conj (z * conj w) by simp [mul_comm], stieltjesSeries_conj,
        RCLike.norm_conj]
    simp_rw [hconj]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [K]; ring)
  have hlp_sum : HasSum (fun n : ℕ ↦ ‖c n‖ ^ 2) (‖H‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) cf
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rwa [show ‖cf‖ = ‖H‖ from ((weightedFockMonomialBasis γ m).repr.symm.norm_map cf).symm] at h
  have hterm : ∀ n : ℕ, ‖c n‖ ^ 2 = K * (‖z‖ ^ (2 * n) *
      ∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) * Real.exp (-γ * ‖w‖ ^ m)) := fun n ↦ by
    rw [hcn_sq n, stieltjesMoment_div_Gamma_eq_volume_integral hγ hm n]
    have hint_eq : (∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) *
          Real.exp (-γ * ‖w‖ ^ m)) =
        (stieltjesMoment α m n ^ 2)⁻¹ * ∫ w : ℂ, ‖w‖ ^ (2 * n) * Real.exp (-γ * ‖w‖ ^ m) := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; ring)
    rw [hint_eq]; dsimp only [K]; ring
  have hscaled := (hlp_sum.congr_fun fun n ↦ (hterm n).symm).mul_left K⁻¹
  rw [hH_norm, inv_mul_cancel_left₀ hK_pos.ne'] at hscaled
  exact hscaled.congr_fun fun n ↦ (inv_mul_cancel_left₀ hK_pos.ne' _).symm
/-- `tsum` form of the radial Parseval series expansion (`0 < α, m`, `0 ≤ δ`). -/
theorem integral_norm_stieltjesSeries_sq_mul_exp {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hδ : 0 ≤ δ) (z : ℂ) :
    (∫ w : ℂ, ‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-(α + δ) * ‖w‖ ^ m)) =
      ∑' n : ℕ, ‖z‖ ^ (2 * n) *
        ∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) * Real.exp (-(α + δ) * ‖w‖ ^ m) :=
  (hasSum_integral_norm_stieltjesSeries_sq_mul_exp hα hm hδ z).tsum_eq.symm
/-- Stieltjes moment series for `berezinTransformFun α m (radialExpTest m δ) z` (`0 ≤ δ`). -/
theorem berezinTransformFun_radialExpTest {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    (z : ℂ) : berezinTransformFun α m (radialExpTest m δ) z =
      (((m * α ^ (2 / m) / (2 * π * stieltjesSeriesReal α m (‖z‖ ^ 2))) *
        ∑' n : ℕ, ‖z‖ ^ (2 * n) * ∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) *
          Real.exp (-(α + δ) * ‖w‖ ^ m) : ℝ) : ℂ) := by
  have heq : (fun w : ℂ ↦ radialExpTest m δ w *
        ((‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ m) : ℝ) : ℂ)) =
      fun w : ℂ ↦ RCLike.ofReal
        (‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-(α + δ) * ‖w‖ ^ m)) := by
    ext w; rw [RCLike.ofReal_eq_complex_ofReal, radialExpTest_apply, ← Complex.ofReal_mul,
      show -(α + δ) * ‖w‖ ^ m = -δ * ‖w‖ ^ m + -α * ‖w‖ ^ m by ring, Real.exp_add]
    congr 1; ring
  rw [berezinTransformFun_eq_volume_integral hα hm, heq, integral_ofReal,
    RCLike.ofReal_eq_complex_ofReal, integral_norm_stieltjesSeries_sq_mul_exp hα hm hδ z,
    Complex.ofReal_mul]
/-- Real-part Stieltjes moment series for `berezinTransformFun α m (radialExpTest m δ) z`. -/
theorem re_berezinTransformFun_radialExpTest {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    (z : ℂ) : (berezinTransformFun α m (radialExpTest m δ) z).re =
      (m * α ^ (2 / m) / (2 * π * stieltjesSeriesReal α m (‖z‖ ^ 2))) * ∑' n : ℕ, ‖z‖ ^ (2 * n) *
        ∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) * Real.exp (-(α + δ) * ‖w‖ ^ m) := by
  rw [berezinTransformFun_radialExpTest hα hm hδ z, Complex.ofReal_re]
/-- Radial Berezin moment integral `U_{α,β}(n)` (`arXiv:2510.07887`). -/
def berezinMomentIntegral (m α β : ℝ) (n : ℕ) : ℝ :=
  (α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) *
    ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-β * ‖z‖ ^ m) / stieltjesSeriesReal α m (‖z‖ ^ 2)
/-- Definitional equation for `berezinMomentIntegral`. -/
theorem berezinMomentIntegral_def (m α β : ℝ) (n : ℕ) : berezinMomentIntegral m α β n =
    (α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) *
      ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-β * ‖z‖ ^ m) /
        stieltjesSeriesReal α m (‖z‖ ^ 2) := by rfl
/-- Integrability of `z ↦ ‖z‖ ^ q * exp (-β * ‖z‖ ^ m) / S_{α,m}(‖z‖²)` (`-2 < q`). -/
theorem integrable_rpow_mul_exp_div_stieltjesSeriesReal {m α β q : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hq : -2 < q) : Integrable (fun z : ℂ ↦ ‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m) /
      stieltjesSeriesReal α m (‖z‖ ^ 2)) volume := by
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  have hmeas : Measurable fun z : ℂ ↦
      ‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m) / stieltjesSeriesReal α m (‖z‖ ^ 2) := by
    have hc := (contDiff_stieltjesSeriesReal hα hm).continuous.measurable; fun_prop
  refine ((integrable_rpow_mul_exp_neg_mul_rpow_of_pos hm hq hβ).const_mul
    (Real.Gamma (2 / m))).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hS := inv_Gamma_le_stieltjesSeriesReal hα hm (sq_nonneg ‖z‖)
  have hS_pos := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)
  have hnum_nn : 0 ≤ ‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) q) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn hS_pos.le), div_le_iff₀ hS_pos]
  calc ‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m)
      = (‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m)) * (Real.Gamma (2 / m) * (Real.Gamma (2 / m))⁻¹) := by
        rw [mul_inv_cancel₀ hG.ne', mul_one]
    _ ≤ (‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m)) *
          (Real.Gamma (2 / m) * stieltjesSeriesReal α m (‖z‖ ^ 2)) := by gcongr
    _ = Real.Gamma (2 / m) * (‖z‖ ^ q * Real.exp (-β * ‖z‖ ^ m)) *
          stieltjesSeriesReal α m (‖z‖ ^ 2) := by ring
/-- Integrability of `z ↦ ‖z‖ ^ k * exp (-β * ‖z‖ ^ m) / S_{α,m}(‖z‖²)` (`0 < m, α, β`, `k : ℕ`). -/
theorem integrable_norm_pow_mul_exp_div_stieltjesSeriesReal {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-β * ‖z‖ ^ m) /
      stieltjesSeriesReal α m (‖z‖ ^ 2)) volume := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_div_stieltjesSeriesReal hm hα hβ
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-2 : ℝ) < (k : ℝ))
/-- Strict positivity `0 < berezinMomentIntegral m α β n` for `0 < m`, `0 < α`, and `0 < β`. -/
theorem berezinMomentIntegral_pos {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    0 < berezinMomentIntegral m α β n := by
  rw [berezinMomentIntegral_def]
  have hGn : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  refine mul_pos (by positivity) ?_
  have hcont : Continuous fun z : ℂ ↦
      ‖z‖ ^ (2 * n) * Real.exp (-β * ‖z‖ ^ m) / stieltjesSeriesReal α m (‖z‖ ^ 2) := by
    have hc := (contDiff_stieltjesSeriesReal hα hm).continuous
    have hrpow : Continuous fun z : ℂ ↦ ‖z‖ ^ m := continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
    refine (Continuous.mul (by fun_prop) (Real.continuous_exp.comp
      (continuous_const.mul hrpow))).div (hc.comp (by fun_prop)) fun z ↦
      (stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)).ne'
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (1 : ℂ)) hcont
    (integrable_norm_pow_mul_exp_div_stieltjesSeriesReal hm hα hβ (2 * n))
    (fun z ↦ div_nonneg (by positivity) (stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)).le) ?_
  have hS1 := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖(1 : ℂ)‖)
  exact (div_pos (by simp only [norm_one, one_pow, one_mul]; exact Real.exp_pos _) hS1).ne'
private lemma hasSum_integral_of_nonneg {v : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hv_meas : ∀ n, Measurable (v n)) (hv_nn : ∀ n z, 0 ≤ v n z)
    (hv_sum : ∀ z, HasSum (fun n ↦ v n z) (g z)) (hg_int : Integrable g volume) :
    HasSum (fun n : ℕ ↦ ∫ z : ℂ, v n z) (∫ z : ℂ, g z) := by
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦
    (hv_nn 0 z).trans (le_hasSum (hv_sum z) 0 fun k _ ↦ hv_nn k z)
  have hv_int : ∀ n, Integrable (v n) volume := fun n ↦
    hg_int.mono' (hv_meas n).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hv_nn n z)]; exact le_hasSum (hv_sum z) n fun k _ ↦ hv_nn k z)
  have hlint : (∫⁻ z : ℂ, ENNReal.ofReal (g z)) = ∑' n : ℕ, ∫⁻ z : ℂ, ENNReal.ofReal (v n z) := by
    have htsum_eq : ∀ z : ℂ, ENNReal.ofReal (g z) = ∑' n : ℕ, ENNReal.ofReal (v n z) := fun z ↦ by
      rw [← (hv_sum z).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hv_nn n z)
        (hv_sum z).summable]
    simp_rw [htsum_eq]; exact lintegral_tsum fun n ↦ (hv_meas n).ennreal_ofReal.aemeasurable
  have hfin : (∑' n : ℕ, ∫⁻ z : ℂ, ENNReal.ofReal (v n z)) ≠ ∞ := by
    rw [← hlint]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)).mp hg_int.hasFiniteIntegral).ne
  have hsum_tr := ENNReal.summable_toReal hfin
  have htr_eq : (∫⁻ z : ℂ, ENNReal.ofReal (g z)).toReal =
      ∑' n : ℕ, (∫⁻ z : ℂ, ENNReal.ofReal (v n z)).toReal := by
    rw [hlint, ENNReal.tsum_toReal_eq (fun n ↦
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ (hv_nn n))).mp (hv_int n).hasFiniteIntegral).ne)]
  have hg_tr := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_int.aestronglyMeasurable
  have hv_tr : ∀ n : ℕ, (∫ z : ℂ, v n z) = (∫⁻ z : ℂ, ENNReal.ofReal (v n z)).toReal := fun n ↦
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hv_nn n)) (hv_int n).aestronglyMeasurable
  rw [hg_tr, htr_eq]; exact hsum_tr.hasSum.congr_fun hv_tr
private lemma radial_moment_integral_eq {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    (n : ℕ) : (∫ w : ℂ, (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) * Real.exp (-(α + δ) * ‖w‖ ^ m))
      = (2 * π / m) * (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
        (α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) := by
  have hγ : 0 < α + δ := by linarith
  have hGn : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have heq : (fun w : ℂ ↦ (‖w‖ ^ (2 * n) / stieltjesMoment α m n ^ 2) *
        Real.exp (-(α + δ) * ‖w‖ ^ m)) = fun w : ℂ ↦ (stieltjesMoment α m n ^ 2)⁻¹ *
        (‖w‖ ^ (2 * (n : ℝ)) * Real.exp (-(α + δ) * ‖w‖ ^ m)) := by
    ext w; rw [← Real.rpow_natCast ‖w‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [heq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow_of_pos hm (by linarith : (-2 : ℝ) < 2 * (n : ℝ)) hγ]
  have hrpow1 : (α + δ) ^ (-(2 * (n : ℝ) + 2) / m) =
      (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) := by
    rw [add_comm δ α, one_div, Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, neg_div]
  have hs_sq : (stieltjesMoment α m n ^ 2)⁻¹ * Real.Gamma ((2 * (n : ℝ) + 2) / m) =
      α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m) := by
    rw [stieltjesMoment_def, show 2 * ((n : ℝ) + 1) / m = (2 * (n : ℝ) + 2) / m by ring,
      mul_pow, ← Real.rpow_natCast (α ^ (-2 * (n : ℝ) / m)) 2, ← Real.rpow_mul hα.le,
      show (-2 * (n : ℝ) / m) * (2 : ℕ) = -(4 * (n : ℝ) / m) by push_cast; ring,
      Real.rpow_neg hα.le]
    field_simp [hGn.ne', (Real.rpow_pos_of_pos hα (4 * (n : ℝ) / m)).ne']
  rw [hrpow1]
  calc (stieltjesMoment α m n ^ 2)⁻¹ *
        (2 * π / m * (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
          Real.Gamma ((2 * (n : ℝ) + 2) / m))
      = 2 * π / m * (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
          ((stieltjesMoment α m n ^ 2)⁻¹ * Real.Gamma ((2 * (n : ℝ) + 2) / m)) := by ring
    _ = 2 * π / m * (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
          (α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) := by rw [hs_sq]
/-- Convergent series `HasSum` for `(B_{β,m} B_{α,m} f_δ)(0)` (`0 < m`, `0 < α`, `0 < β`,
`0 ≤ δ`). -/
theorem hasSum_berezinTransform_comp_radialExp {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) : HasSum (fun n : ℕ ↦
      (((m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
        ((1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n) : ℝ) : ℂ))
      (berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0) := by
  have hγ : 0 < δ + α := by linarith
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  let v : ℕ → ℂ → ℝ := fun n z ↦ α ^ (2 / m) * (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
    ((α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) *
      (‖z‖ ^ (2 * n) * Real.exp (-β * ‖z‖ ^ m) / stieltjesSeriesReal α m (‖z‖ ^ 2)))
  let g : ℂ → ℝ := fun z ↦
    (berezinTransformFun α m (radialExpTest m δ) z).re * Real.exp (-β * ‖z‖ ^ m)
  have hv_sum : ∀ z : ℂ, HasSum (fun n ↦ v n z) (g z) := fun z ↦ by
    have hS_pos := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)
    have hs1 := (hasSum_integral_norm_stieltjesSeries_sq_mul_exp hα hm hδ z).mul_left
      (m * α ^ (2 / m) / (2 * π * stieltjesSeriesReal α m (‖z‖ ^ 2)))
    have hb_re : (berezinTransformFun α m (radialExpTest m δ) z).re =
        (m * α ^ (2 / m) / (2 * π * stieltjesSeriesReal α m (‖z‖ ^ 2))) *
          ∫ w : ℂ, ‖stieltjesSeries α m (z * conj w)‖ ^ 2 * Real.exp (-(α + δ) * ‖w‖ ^ m) := by
      rw [re_berezinTransformFun_radialExpTest hα hm hδ z,
        integral_norm_stieltjesSeries_sq_mul_exp hα hm hδ z]
    have hs2 := hs1.mul_right (Real.exp (-β * ‖z‖ ^ m)); rw [← hb_re] at hs2
    refine hs2.congr_fun fun n ↦ ?_
    rw [radial_moment_integral_eq hα hm hδ n]; dsimp only [v]
    field_simp [hm.ne', Real.pi_pos.ne', hS_pos.ne']
  have hv_meas : ∀ n : ℕ, Measurable (v n) := fun n ↦ by
    have hc := (contDiff_stieltjesSeriesReal hα hm).continuous.measurable; dsimp only [v]; fun_prop
  have hv_nn : ∀ (n : ℕ) (z : ℂ), 0 ≤ v n z := fun n z ↦ by
    have hGn : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
    have hS_pos := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖); dsimp only [v]; positivity
  have hg_int : Integrable g volume := by
    have hcont : Continuous fun z : ℂ ↦ (berezinTransformFun α m (radialExpTest m δ) z).re := by
      simp_rw [← berezinTransformFun_radialExpLp hα hm hδ]
      exact Complex.continuous_re.comp (continuous_berezinTransformFun hα hm (radialExpLp m δ))
    have hexp_int : Integrable (fun z : ℂ ↦ Real.exp (-β * ‖z‖ ^ m)) volume := by
      simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_exp_neg_mul_rpow hm hβ 0
    refine (hexp_int.const_mul ‖radialExpLp m δ‖).mono'
      (hcont.measurable.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [← berezinTransformFun_radialExpLp hα hm hδ]
    exact (Complex.abs_re_le_norm _).trans (norm_berezinTransformFun_le hα hm (radialExpLp m δ) z)
  have hint_sum := hasSum_integral_of_nonneg hv_meas hv_nn hv_sum hg_int
  have hv_int_eq : ∀ n : ℕ, (∫ z : ℂ, v n z) =
      α ^ (2 / m) * ((1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n) :=
    fun n ↦ by dsimp only [v]; rw [integral_const_mul, integral_const_mul,
      ← berezinMomentIntegral_def, mul_assoc]
  have hber_eq : berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
      (((m * β ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) * ∫ z : ℂ, g z : ℝ) : ℂ) := by
    rw [berezinTransformFun_berezinTransform hβ hα hm, berezinTransformFun_zero hβ hm]
    simp_rw [berezinTransformFun_radialExpLp hα hm hδ]
    have hreal : ∀ z : ℂ, berezinTransformFun α m (radialExpTest m δ) z *
        (Real.exp (-β * ‖z‖ ^ m) : ℂ) = RCLike.ofReal (g z) := fun z ↦ by
      dsimp only [g]; rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]; congr 1
      rw [berezinTransformFun_radialExpTest hα hm hδ z, Complex.ofReal_re]
    simp_rw [hreal]; rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]
  have hreal_sum := (hint_sum.congr_fun fun n ↦ (hv_int_eq n).symm).mul_left
    (m * β ^ (2 / m) / (2 * π * Real.Gamma (2 / m)))
  have h_ofReal := Complex.ofRealCLM.hasSum hreal_sum
  simp only [Complex.ofRealCLM_apply] at h_ofReal; rw [← hber_eq] at h_ofReal
  refine h_ofReal.congr_fun fun n ↦ ?_; congr 1; rw [Real.mul_rpow hα.le hβ.le]; ring
/-- Summability of `n ↦ (1 / (δ + α)) ^ ((2n + 2) / m) * U_{α,β}(n)` (`0 < m, α, β`, `0 ≤ δ`). -/
theorem summable_berezinMomentIntegral_mul {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hδ : 0 ≤ δ) : Summable fun n : ℕ ↦
      (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n := by
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  have hK : m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m)) ≠ 0 := by positivity
  have hs := (Complex.reCLM.hasSum (hasSum_berezinTransform_comp_radialExp hm hα hβ hδ)).summable
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hs
  exact (hs.mul_left (m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m)))⁻¹).congr fun n ↦
    inv_mul_cancel_left₀ hK _
/-- Iterated Berezin moment series at `0` in terms of `berezinMomentIntegral` (`0 ≤ δ`). -/
theorem berezinTransformFun_comp_radialExpLp_zero {m α β δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) :
    berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
      (((m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
        ∑' n : ℕ, (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
          berezinMomentIntegral m α β n : ℝ) : ℂ) := by
  rw [← (hasSum_berezinTransform_comp_radialExp hm hα hβ hδ).tsum_eq, ← Complex.ofReal_tsum,
    tsum_mul_left]
/-- Explicit integral series expansion of `(B_{β,m} B_{α,m} f_δ)(0)` (`0 ≤ δ`). -/
theorem berezinTransformFun_comp_radialExpLp_zero_eq_tsum_integral {m α β δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
      (((m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m))) *
        ∑' n : ℕ, (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) *
          (α ^ (4 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) *
            ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-β * ‖z‖ ^ m) /
              stieltjesSeriesReal α m (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [berezinTransformFun_comp_radialExpLp_zero hm hα hβ hδ]
  simp_rw [berezinMomentIntegral_def, mul_assoc]
/-- Geometric growth bound `U_{α,β}(n) ≤ C * α ^ (2n / m)` (`0 < m, α, β`) from `δ = 0`. -/
theorem exists_berezinMomentIntegral_le {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, berezinMomentIntegral m α β n ≤ C * α ^ (2 * (n : ℝ) / m) := by
  have hsum := summable_berezinMomentIntegral_mul hm hα hβ (le_refl (0 : ℝ))
  let S : ℝ := ∑' n : ℕ, (1 / (0 + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n
  have hle : ∀ n : ℕ, (1 / (0 + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n ≤ S :=
    fun n ↦ le_hasSum hsum.hasSum n fun k _ ↦
      mul_nonneg (by positivity) (berezinMomentIntegral_pos hm hα hβ k).le
  have hS_pos : 0 < S :=
    (mul_pos (by positivity) (berezinMomentIntegral_pos hm hα hβ 0)).trans_le (hle 0)
  refine ⟨S * α ^ (2 / m), by positivity, fun n ↦ ?_⟩; have hn := hle n
  rw [zero_add, one_div, Real.inv_rpow hα.le, inv_mul_le_iff₀ (by positivity)] at hn
  exact hn.trans_eq (by
    rw [show (2 * (n : ℝ) + 2) / m = 2 / m + 2 * (n : ℝ) / m by ring, Real.rpow_add hα]; ring)
/-- Equality of moment series in `δ > 0` implied by commutativity at `0`. -/
theorem tsum_berezinMomentIntegral_eq_of_comm_zero {m α β : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (hcomm : ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0) {δ : ℝ} (hδ : 0 < δ) :
    (∑' n : ℕ, (1 / (δ + α)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m α β n) =
      ∑' n : ℕ, (1 / (δ + β)) ^ ((2 * (n : ℝ) + 2) / m) * berezinMomentIntegral m β α n := by
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
  have hK : m * (α * β) ^ (2 / m) / (2 * π * Real.Gamma (2 / m)) ≠ 0 := by positivity
  have h0 := hcomm δ hδ
  rw [berezinTransformFun_comp_radialExpLp_zero hm hα hβ hδ.le,
    berezinTransformFun_comp_radialExpLp_zero hm hβ hα hδ.le, mul_comm β α] at h0
  exact mul_left_cancel₀ hK (Complex.ofReal_injective h0)
private lemma scaled_term_eq_delta_term {m α t : ℝ} (hm : 0 < m) (hα : 0 < α) (ht : 0 < t)
    (n : ℕ) : t ^ (n + 1) / (1 + α * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) =
      (1 / (t ^ (-m / 2) + α)) ^ ((2 * (n : ℝ) + 2) / m) := by
  have hδ : 0 < t ^ (-m / 2) := Real.rpow_pos_of_pos ht _
  have hden : 0 < 1 + α * t ^ (m / 2) := by positivity
  have hbase : 1 / (t ^ (-m / 2) + α) = t ^ (m / 2) / (1 + α * t ^ (m / 2)) := by
    have hprod : t ^ (m / 2) * t ^ (-m / 2) = 1 := by
      rw [← Real.rpow_add ht, show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero]
    rw [div_eq_div_iff (by positivity) hden.ne', one_mul, mul_add, hprod, mul_comm (t ^ (m / 2)) α]
  rw [hbase, Real.div_rpow (Real.rpow_nonneg ht.le _) hden.le, ← Real.rpow_mul ht.le,
    show m / 2 * ((2 * (n : ℝ) + 2) / m) = ((n + 1 : ℕ) : ℝ) by push_cast; field_simp [hm.ne'],
    Real.rpow_natCast]
/-- Summability of `n ↦ t ^ n / (1 + α * t ^ (m / 2)) ^ ((2n + 2) / m) * U_{α,β}(n)` (`0 < t`). -/
theorem summable_berezinMomentIntegral_scaled {m α β t : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hβ : 0 < β) (ht : 0 < t) : Summable fun n : ℕ ↦
      t ^ n / (1 + α * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) *
        berezinMomentIntegral m α β n := by
  have hδ : 0 ≤ t ^ (-m / 2) := (Real.rpow_pos_of_pos ht _).le
  refine ((summable_berezinMomentIntegral_mul hm hα hβ hδ).mul_left t⁻¹).congr fun n ↦ ?_
  rw [← scaled_term_eq_delta_term hm hα ht n, pow_succ']; field_simp [ht.ne']
/-- Scaled power-series identity with `t ^ (n + 1)` for `0 < t` under commutativity at `0`. -/
theorem tsum_berezinMomentIntegral_pow_succ_eq {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t ^ (n + 1) / (1 + α * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) *
        berezinMomentIntegral m α β n) =
      ∑' n : ℕ, t ^ (n + 1) / (1 + β * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) *
        berezinMomentIntegral m β α n := by
  simp_rw [scaled_term_eq_delta_term hm hα ht, scaled_term_eq_delta_term hm hβ ht]
  exact tsum_berezinMomentIntegral_eq_of_comm_zero hm hα hβ hcomm (Real.rpow_pos_of_pos ht _)
/-- Scaled power-series identity with `t ^ n` for `0 < t` under commutativity at `0`. -/
theorem tsum_berezinMomentIntegral_scaled_eq {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ →
      berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 =
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t ^ n / (1 + α * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) *
        berezinMomentIntegral m α β n) =
      ∑' n : ℕ, t ^ n / (1 + β * t ^ (m / 2)) ^ ((2 * (n : ℝ) + 2) / m) *
        berezinMomentIntegral m β α n := by
  refine mul_left_cancel₀ ht.ne' ?_; rw [← tsum_mul_left, ← tsum_mul_left]
  simp_rw [show ∀ (n : ℕ) (D U : ℝ), t * (t ^ n / D * U) = t ^ (n + 1) / D * U from
    fun n D U ↦ by rw [pow_succ']; ring]
  exact tsum_berezinMomentIntegral_pow_succ_eq hm hα hβ hcomm ht
/-! ### 4. Classical Fock Case `m = 2`: Gaussian Convolution Semigroup and Commutativity -/
private lemma norm_sub_sq_eq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * conj w).re + ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring
/-- Gaussian convolution formula for the classical Fock Berezin transform (`m = 2`, `0 < α`):
`berezinTransformFun α 2 f z = (α / π) * ∫ w, f w * exp (-α * ‖z - w‖ ^ 2)`. -/
theorem berezinTransformFun_two {α : ℝ} (hα : 0 < α) (f : ℂ → ℂ) (z : ℂ) :
    berezinTransformFun α 2 f z =
      ((α / π : ℝ) : ℂ) * ∫ w : ℂ, f w * (Real.exp (-α * ‖z - w‖ ^ 2) : ℂ) := by
  rw [berezinTransformFun_eq_volume_integral hα zero_lt_two f z, div_self two_ne_zero,
    Real.rpow_one, stieltjesSeriesReal_two hα]
  have hpre : 2 * α / (2 * π * Real.exp (α * ‖z‖ ^ 2)) = (α / π) * Real.exp (-α * ‖z‖ ^ 2) := by
    rw [neg_mul, Real.exp_neg]; field_simp [Real.pi_pos.ne', (Real.exp_pos (α * ‖z‖ ^ 2)).ne']
  rw [hpre, Complex.ofReal_mul, mul_assoc, ← integral_const_mul]; congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  rw [stieltjesSeries_two hα, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.rpow_two,
    ← mul_left_comm (f w), ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
    norm_sub_sq_eq z w]
  congr 3; ring
private lemma gaussian_complete_square {α β : ℝ} (hαβ : α + β ≠ 0) (z u w : ℂ) :
    α * ‖z - u‖ ^ 2 + β * ‖u - w‖ ^ 2 =
      (α + β) * ‖u - ((α : ℂ) * z + (β : ℂ) * w) / ((α + β : ℝ) : ℂ)‖ ^ 2 +
        (α * β / (α + β)) * ‖z - w‖ ^ 2 := by
  have hc : (((α : ℂ) * z + (β : ℂ) * w) / ((α + β : ℝ) : ℂ)).re =
      (α * z.re + β * w.re) / (α + β) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]; ring
  have hs : (((α : ℂ) * z + (β : ℂ) * w) / ((α + β : ℝ) : ℂ)).im =
      (α * z.im + β * w.im) / (α + β) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]; ring
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc, hs]
  field_simp [hαβ]; ring
private lemma integral_exp_neg_mul_norm_sub_sq {γ : ℝ} (hγ : 0 < γ) (c : ℂ) :
    (∫ u : ℂ, Real.exp (-γ * ‖u - c‖ ^ 2)) = π / γ := by
  have htrans : (∫ u : ℂ, Real.exp (-γ * ‖u - c‖ ^ 2)) =
      ∫ u : ℂ, Real.exp (-γ * ‖u‖ ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using integral_sub_right_eq_self
      (fun u : ℂ ↦ Real.exp (-γ * ‖u‖ ^ 2)) c
  rw [htrans, integral_exp_neg_mul_rpow_of_pos zero_lt_two hγ, div_self two_ne_zero,
    Real.Gamma_one, mul_one, show -2 / (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp [hγ.ne']
private lemma integrable_exp_neg_mul_norm_sub_sq {γ : ℝ} (hγ : 0 < γ) (c : ℂ) :
    Integrable (fun u : ℂ ↦ Real.exp (-γ * ‖u - c‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_; rw [integral_exp_neg_mul_norm_sub_sq hγ c]; positivity
private lemma integral_gaussian_conv_kernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z w : ℂ) :
    (∫ u : ℂ, Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2)) =
      (π / (α + β)) * Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2) := by
  have hαβ : 0 < α + β := add_pos hα hβ
  let c : ℂ := ((α : ℂ) * z + (β : ℂ) * w) / ((α + β : ℝ) : ℂ)
  have heq : (fun u : ℂ ↦ Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2)) =
      fun u : ℂ ↦ Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2) *
        Real.exp (-(α + β) * ‖u - c‖ ^ 2) := by
    ext u; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hsq := gaussian_complete_square hαβ.ne' z u w; dsimp only [c]; linarith
  rw [heq, integral_const_mul, integral_exp_neg_mul_norm_sub_sq hαβ c, mul_comm]
/-- Pointwise Gaussian convolution semigroup identity for `m = 2` (`0 < α`, `0 < β`). -/
theorem berezinTransformFun_two_comp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) (z : ℂ) :
    berezinTransformFun α 2 (berezinTransform β 2 f) z =
      berezinTransformFun (α * β / (α + β)) 2 f z := by
  have hαβ : 0 < α + β := add_pos hα hβ; have hγ : 0 < α * β / (α + β) := by positivity
  rw [berezinTransformFun_berezinTransform hα hβ zero_lt_two f z, berezinTransformFun_two hα,
    berezinTransformFun_two hγ]; simp_rw [berezinTransformFun_two hβ]
  let H : ℂ × ℂ → ℂ := fun p ↦
    f p.2 * ((Real.exp (-α * ‖z - p.1‖ ^ 2) * Real.exp (-β * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ)
  have hf_bdd := ae_norm_Lp_top_le f
  have hH_meas : AEStronglyMeasurable H ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    have hg_cont : Continuous fun p : ℂ × ℂ ↦
        ((Real.exp (-α * ‖z - p.1‖ ^ 2) * Real.exp (-β * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) := by fun_prop
    exact ((Lp.aestronglyMeasurable f).comp_snd).mul hg_cont.aestronglyMeasurable
  have hH_int : Integrable H ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    rw [integrable_prod_iff hH_meas]
    have hslice : ∀ u : ℂ, Integrable (fun w : ℂ ↦ H (u, w)) volume := fun u ↦ by
      have hk : Integrable (fun w : ℂ ↦
          Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2)) volume := by
        simpa only [norm_sub_rev u] using
          (integrable_exp_neg_mul_norm_sub_sq hβ u).const_mul (Real.exp (-α * ‖z - u‖ ^ 2))
      exact hk.ofReal.bdd_mul (Lp.aestronglyMeasurable f) hf_bdd
    refine ⟨ae_of_all _ hslice, ?_⟩
    have hu_dom : Integrable (fun u : ℂ ↦ (‖f‖ * (π / β)) * Real.exp (-α * ‖z - u‖ ^ 2)) := by
      simpa only [norm_sub_rev z] using
        (integrable_exp_neg_mul_norm_sub_sq hα z).const_mul (‖f‖ * (π / β))
    refine hu_dom.mono' (hH_meas.norm.integral_prod_right') (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hw_int : Integrable (fun w : ℂ ↦
        ‖f‖ * (Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2))) volume := by
      simpa only [norm_sub_rev u] using ((integrable_exp_neg_mul_norm_sub_sq hβ u).const_mul
        (Real.exp (-α * ‖z - u‖ ^ 2))).const_mul ‖f‖
    have hle_int : (∫ w : ℂ, ‖H (u, w)‖) ≤
        ∫ w : ℂ, ‖f‖ * (Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2)) := by
      refine integral_mono_ae (hslice u).norm hw_int ?_; filter_upwards [hf_bdd] with w hw
      dsimp only [H]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    refine hle_int.trans_eq ?_
    have hsub_rev : (fun w : ℂ ↦ Real.exp (-β * ‖u - w‖ ^ 2)) =
        fun w : ℂ ↦ Real.exp (-β * ‖w - u‖ ^ 2) := funext fun _ ↦ by rw [norm_sub_rev]
    rw [integral_const_mul, integral_const_mul, hsub_rev,
      integral_exp_neg_mul_norm_sub_sq hβ u]; ring
  have hpull : (∫ u : ℂ, (((β / π : ℝ) : ℂ) * ∫ w : ℂ, f w * (Real.exp (-β * ‖u - w‖ ^ 2) : ℂ)) *
        (Real.exp (-α * ‖z - u‖ ^ 2) : ℂ)) = ((β / π : ℝ) : ℂ) * ∫ u : ℂ, ∫ w : ℂ, H (u, w) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [H]
    rw [mul_assoc, mul_comm _ (Real.exp (-α * ‖z - u‖ ^ 2) : ℂ), ← integral_const_mul]; congr 1
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [Complex.ofReal_mul]; ring)
  rw [hpull, ← mul_assoc, integral_integral_swap hH_int]
  have dinner : (∫ w : ℂ, ∫ u : ℂ, H (u, w)) = ((π / (α + β) : ℝ) : ℂ) *
      ∫ w : ℂ, f w * (Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only [H]
    simp_rw [← RCLike.ofReal_eq_complex_ofReal]
    rw [integral_const_mul, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
      integral_gaussian_conv_kernel hα hβ z w, Complex.ofReal_mul]; ring
  rw [dinner, ← mul_assoc]; congr 1; push_cast; field_simp [Real.pi_pos.ne', hαβ.ne']
/-- Gaussian convolution semigroup law on `L∞(ℂ)` for `m = 2` (`0 < α`, `0 < β`). -/
theorem berezinTransform_two_comp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : berezinTransform α 2 (berezinTransform β 2 f) =
      berezinTransform (α * β / (α + β)) 2 f :=
  (berezinTransform_eq_iff_berezinTransformFun_eq hα zero_lt_two (by positivity) zero_lt_two _ _).2
    (berezinTransformFun_two_comp hα hβ f)
/-- Commutativity of classical Fock Berezin transforms (`m = 2`, `0 < α`, `0 < β`) on `L∞(ℂ)`. -/
theorem berezinTransform_two_comm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℂ ∞ (volume : Measure ℂ)) : berezinTransform α 2 (berezinTransform β 2 f) =
      berezinTransform β 2 (berezinTransform α 2 f) := by
  rw [berezinTransform_two_comp hα hβ, berezinTransform_two_comp hβ hα, mul_comm α β, add_comm α β]
end Papers.arxiv_2510_07887
