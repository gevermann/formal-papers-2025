module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07568.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Uniform Convergence of Fractional Orlicz Energies on Bounded $C^2$ Sets (`arXiv:2502.07568v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
pointwise, locally uniform, and globally uniform convergence of the fractional Orlicz energy
density $\mathcal{F}_s$ and energy functional $\mathcal{J}_s$ toward the local limit energy
$\mathcal{J}$ as $s \uparrow 1$ on $C^2$-bounded families without any $\Delta_2$ growth
assumption (`CFBS_arxiv.tex`, Section 3,
`Lemma \ref{lema.converg.unif}` and the Remark at lines 592–597).

## Main declarations

* `fracEnergyDensity_toReal_sub_limitYoungFuncVec_le`: explicit uniform error bound between
  `fracEnergyDensity A μ s u x` and `limitYoungFuncVec A μ (gradient u x)` for every
  `u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C`.
* `fracEnergyDensity_lt_top_of_ec2Norm_le`: finiteness of `fracEnergyDensity A μ s u x` on
  $C^2$-bounded functions.
* `setLIntegral_fracEnergyDensity_toReal_sub_le`: local uniform bound on `Metric.ball 0 R`
  between `fracEnergy A μ s` and `limitEnergyClassical A μ` without compact support assumptions.
* `tendsto_setLIntegral_fracEnergyDensity_seq`: sequential convergence along $C^2$-bounded
  sequences converging in $C^1$ on `Metric.ball 0 R` (`CFBS_arxiv.tex`, Remark at lines 592–597).
* `tendsto_fracEnergy_limitEnergyClassical_of_ec2Norm_le`: uniform convergence
  `fracEnergy A μ s u → limitEnergyClassical A μ u` as `s → 𝓝[<] 1` on $C^2$-bounded subsets
  supported in a fixed ball `Metric.closedBall 0 R` (`CFBS_arxiv.tex`,
  `Lemma \ref{lema.converg.unif}`).

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 3, `\eqref{conv.puntual}` and `\eqref{cota.error}` (lines 531–545):
  `fracEnergyDensity_toReal_sub_limitYoungFuncVec_le`.
* Section 3, `Lemma \ref{lema.converg.unif}` (lines 516–589):
  `setLIntegral_fracEnergyDensity_toReal_sub_le`,
  `tendsto_fracEnergy_limitEnergyClassical_of_ec2Norm_le`.
* Section 3, Remark (lines 592–597): `tendsto_setLIntegral_fracEnergyDensity_seq`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

section AnalyticEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global Lipschitz bound of an $N$-function `A` on `[0, C]`: for `0 ≤ a ≤ C` and `0 ≤ b ≤ C`,
`|A a - A b| ≤ A (C + 1) * |a - b|`. -/
private lemma abs_nFunction_sub_le_of_le {A : ℝ → ℝ} (hA : IsNFunction A) {C a b : ℝ}
    (ha0 : 0 ≤ a) (haC : a ≤ C) (hb0 : 0 ≤ b) (hbC : b ≤ C) :
    |A a - A b| ≤ A (C + 1) * |a - b| := by
  suffices hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ C →
      A y - A x ≤ A (C + 1) * (y - x) by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.2 (hA.strictMonoOn_Ici.monotoneOn ha0 hb0 hab)), neg_sub,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
      exact hmono ha0 hab hbC
    · rw [abs_of_nonneg (sub_nonneg.2 (hA.strictMonoOn_Ici.monotoneOn hb0 ha0 hba)),
        abs_of_nonneg (sub_nonneg.2 hba)]
      exact hmono hb0 hba haC
  intro x y hx hxy hyC
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · simp
  have hslope1 : (A y - A x) / (y - x) ≤ (A (C + 1) - A y) / ((C + 1) - y) :=
    hA.convexOn.slope_mono_adjacent (mem_univ x) (mem_univ (C + 1)) hxy_lt (by linarith)
  have hslope2 : (A (C + 1) - A y) / ((C + 1) - y) ≤ A (C + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have hAy : 0 ≤ A y := hA.nonneg y
    have hAC1 : 0 ≤ A (C + 1) := hA.nonneg (C + 1)
    nlinarith
  exact (div_le_iff₀ (sub_pos.2 hxy_lt)).1 (hslope1.trans hslope2)

omit [FiniteDimensional ℝ E] in
/-- First-order Lipschitz bound for `u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C`. -/
private lemma abs_sub_le_of_ec2Norm_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_cd : ContDiff ℝ 2 u) (hu_bd : ec2Norm u ≤ ENNReal.ofReal C) (x y : E) :
    |u x - u y| ≤ C * ‖x - y‖ := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hu_cd.differentiable (by decide) z)
    (fun z _ ↦ norm_fderiv_le_of_ec2Norm_le hC hu_bd z) (mem_univ y) (mem_univ x)

/-- Second-order Taylor bound for `u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C`. -/
private lemma abs_taylor_sub_le_of_ec2Norm_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_cd : ContDiff ℝ 2 u) (hu_bd : ec2Norm u ≤ ENNReal.ofReal C) (x h : E) :
    |u (x + h) - u x - inner ℝ (gradient u x) h| ≤ C * ‖h‖ ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu_cd.of_le (by decide)
  have hfd_lip : ∀ z₁ z₂ : E, ‖fderiv ℝ u z₁ - fderiv ℝ u z₂‖ ≤ C * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    simpa [dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hu_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero z)
      (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v)) fun w ↦ by
          have happ : fderiv ℝ (fderiv ℝ u) z v w = iteratedFDeriv ℝ 2 u z ![v, w] :=
            (iteratedFDeriv_two_apply u z ![v, w]).symm
          rw [happ]
          calc
            ‖iteratedFDeriv ℝ 2 u z ![v, w]‖
                ≤ ‖iteratedFDeriv ℝ 2 u z‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → E) i‖ :=
                  ContinuousMultilinearMap.le_opNorm _ _
            _ ≤ C * (‖v‖ * ‖w‖) := by
                  rw [Fin.prod_univ_two]
                  exact mul_le_mul_of_nonneg_right
                    (norm_iteratedFDeriv_two_le_of_ec2Norm_le hC hu_bd z) (by positivity)
            _ = C * ‖v‖ * ‖w‖ := by ring)
      (mem_univ z₂) (mem_univ z₁)
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) - t * inner ℝ (gradient u x) h
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • h) h - inner ℝ (gradient u x) h
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hu_comp : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (fderiv ℝ u (x + t • h) h) t :=
      (hu1.differentiable one_ne_zero (x + t • h)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradient u x) h)
        (1 * inner ℝ (gradient u x) h) t :=
      (hasDerivAt_id t).mul_const _
    have hsub_eq :
        (fun s : ℝ ↦ u (x + s • h)) - (fun s : ℝ ↦ s * inner ℝ (gradient u x) h) = g := by
      ext s; rfl
    have hval_eq : fderiv ℝ u (x + t • h) h - 1 * inner ℝ (gradient u x) h = g' t := by
      simp [g']
    rw [← hsub_eq, ← hval_eq]
    exact hu_comp.sub hlin
  have hg'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ C * ‖h‖ ^ 2 := fun t ht ↦ by
    have hgrad : inner ℝ (gradient u x) h = fderiv ℝ u x h := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [Real.norm_eq_abs, show g' t = (fderiv ℝ u (x + t • h) - fderiv ℝ u x) h by
      simp [g', hgrad]]
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ u (x + t • h) - fderiv ℝ u x) h
    rw [Real.norm_eq_abs] at hop
    calc
      |(fderiv ℝ u (x + t • h) - fderiv ℝ u x) h|
          ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u x‖ * ‖h‖ := hop
      _ ≤ (C * ‖(x + t • h) - x‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hfd_lip (x + t • h) x) (norm_nonneg h)
      _ = C * (|t| * ‖h‖) * ‖h‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ C * (1 * ‖h‖) * ‖h‖ := by
            have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
            gcongr
      _ = C * ‖h‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg'_bd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [g, Real.norm_eq_abs, sub_sub, add_comm] using hmvt

/-- Difference between `|u (x + r • ω) - u x| / r ^ s` and
`r ^ (1 - s) * |inner ℝ ω (gradient u x)|` for `0 < r < 1`, `‖ω‖ = 1`, `0 < s < 1`, and
`ec2Norm u ≤ ENNReal.ofReal C`. -/
private lemma abs_quot_sub_linearized_le {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_cd : ContDiff ℝ 2 u) (hu_bd : ec2Norm u ≤ ENNReal.ofReal C)
    (x : E) {ω : E} (hω : ‖ω‖ = 1) {r s : ℝ} (hr0 : 0 < r) :
    abs (|u (x + r • ω) - u x| / r ^ s - r ^ (1 - s) * |inner ℝ ω (gradient u x)|) ≤
      C * r ^ (2 - s) := by
  have hrs_pos : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
  have hlin : r ^ (1 - s) * |inner ℝ ω (gradient u x)| =
      |inner ℝ (gradient u x) (r • ω)| / r ^ s := by
    rw [real_inner_comm, inner_smul_right, abs_mul, abs_of_nonneg hr0.le, mul_comm r,
      mul_div_assoc, mul_comm |inner ℝ (gradient u x) ω|, Real.rpow_sub hr0, Real.rpow_one]
  rw [hlin, ← sub_div, abs_div, abs_of_nonneg hrs_pos.le, div_le_iff₀ hrs_pos]
  have htri : abs (|u (x + r • ω) - u x| - |inner ℝ (gradient u x) (r • ω)|) ≤
      |u (x + r • ω) - u x - inner ℝ (gradient u x) (r • ω)| :=
    abs_sub_le_iff.2 ⟨abs_sub_abs_le_abs_sub _ _,
      by rw [abs_sub_comm (u (x + r • ω) - u x)]; exact abs_sub_abs_le_abs_sub _ _⟩
  have htay := abs_taylor_sub_le_of_ec2Norm_le hC hu_cd hu_bd x (r • ω)
  have hnorm_rw : ‖r • ω‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hω, mul_one]
  rw [hnorm_rw] at htay
  calc
    abs (|u (x + r • ω) - u x| - |inner ℝ (gradient u x) (r • ω)|)
        ≤ C * r ^ 2 := htri.trans htay
    _ = C * r ^ (2 - s) * r ^ s := by
          rw [mul_assoc, ← Real.rpow_add hr0, sub_add_cancel, Real.rpow_two]

omit [FiniteDimensional ℝ E] in
/-- Pointwise ray bound for `r ∈ Ioo 0 1` and `‖ω‖ = 1`. -/
private lemma ray_nFunction_div_r_le {A : ℝ → ℝ} (hA : IsNFunction A) {C : ℝ} (hC : 0 ≤ C)
    {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_bd : ec2Norm u ≤ ENNReal.ofReal C)
    (x : E) {ω : E} (hω : ‖ω‖ = 1) {r s : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hs1 : s < 1) :
    A (|u (x + r • ω) - u x| / r ^ s) / r ≤ A (C + 1) * C * r ^ (-s) := by
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
  have hL_nn : 0 ≤ A (C + 1) := hA.nonneg _
  have harg_le : |u (x + r • ω) - u x| / r ^ s ≤ C * r ^ (1 - s) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hr.1 s)]
    have hlip := abs_sub_le_of_ec2Norm_le hC hu_cd hu_bd (x + r • ω) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le, hω, mul_one] at hlip
    exact hlip.trans_eq (by rw [mul_assoc, ← Real.rpow_add hr.1, sub_add_cancel, Real.rpow_one])
  have harg_le_C : |u (x + r • ω) - u x| / r ^ s ≤ C :=
    harg_le.trans (mul_le_of_le_one_right hC (Real.rpow_le_one hr.1.le hr.2.le h1s_pos.le))
  have hA_le := abs_nFunction_sub_le_of_le hA
    (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le s)) harg_le_C le_rfl hC
  simp only [hA.map_zero, sub_zero, abs_of_nonneg (hA.nonneg _),
    abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le s))] at hA_le
  calc
    A (|u (x + r • ω) - u x| / r ^ s) / r
        ≤ (A (C + 1) * (C * r ^ (1 - s))) / r :=
          div_le_div_of_nonneg_right (hA_le.trans (mul_le_mul_of_nonneg_left harg_le hL_nn)) hr.1.le
    _ = A (C + 1) * C * (r ^ (1 - s) / r ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
    _ = A (C + 1) * C * r ^ (-s) := by
          rw [← Real.rpow_sub hr.1, show 1 - s - 1 = -s by ring]

/-- Integrability of `r ^ α` on `(0, 1)` for `-1 < α`. -/
private lemma integrableOn_Ioo_zero_one_rpow {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α) (Set.Ioo (0 : ℝ) 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hα

/-- Value of `∫ r in Ioo 0 1, r ^ α` for `-1 < α`. -/
private lemma integral_Ioo_zero_one_rpow {α : ℝ} (hα : -1 < α) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r ^ α = 1 / (α + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- Ray integrability on `Ioo 0 1` for `‖ω‖ = 1` and `s < 1`. -/
private lemma integrableOn_ray_nFunction_div_r {A : ℝ → ℝ} (hA : IsNFunction A) {C : ℝ}
    (hC : 0 ≤ C) {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_bd : ec2Norm u ≤ ENNReal.ofReal C)
    (x : E) {ω : E} (hω : ‖ω‖ = 1) {s : ℝ} (hs1 : s < 1) :
    IntegrableOn (fun r : ℝ ↦ A (|u (x + r • ω) - u x| / r ^ s) / r) (Set.Ioo (0 : ℝ) 1) := by
  have hdom : IntegrableOn (fun r : ℝ ↦ A (C + 1) * C * r ^ (-s))
      (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_Ioo_zero_one_rpow (by linarith)).const_mul _
  have hcont : ContinuousOn (fun r : ℝ ↦ A (|u (x + r • ω) - u x| / r ^ s) / r)
      (Set.Ioo (0 : ℝ) 1) := fun r hr ↦
    ((hA.continuous.continuousAt.comp (((hu_cd.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).abs.continuousAt.div
      (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne'))
      (Real.rpow_pos_of_pos hr.1 s).ne')).div continuousAt_id hr.1.ne').continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (hA.nonneg _) hr.1.le)]
  exact ray_nFunction_div_r_le hA hC hu_cd hu_bd x hω hr hs1

end AnalyticEstimates

section DensityBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Radial substitution `ρ = r ^ (1 - s)` on `(0, 1)`. -/
private lemma one_sub_mul_integral_Ioo_rpow_div_self {f : ℝ → ℝ} {s : ℝ} (hs1 : s < 1) :
    (1 - s) * ∫ r in Set.Ioo (0 : ℝ) 1, f (r ^ (1 - s)) / r =
      ∫ ρ in Set.Ioo (0 : ℝ) 1, f ρ / ρ := by
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
  let φ : ℝ → ℝ := fun r ↦ r ^ (1 - s)
  let φ' : ℝ → ℝ := fun r ↦ (1 - s) * r ^ (-s)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' r) (Set.Ioo (0 : ℝ) 1) r :=
    fun r hr ↦ by
      have hd := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hr.1.ne')
      rw [show 1 - s - 1 = -s by ring] at hd
      exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := congrArg (fun x : ℝ ↦ x ^ (1 - s)⁻¹) heq
    dsimp only [φ] at h1
    rwa [Real.rpow_rpow_inv hr₁.1.le h1s_pos.ne', Real.rpow_rpow_inv hr₂.1.le h1s_pos.ne'] at h1
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext ρ
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_lt_one hr.1.le hr.2 h1s_pos⟩
    · intro hρ
      refine ⟨ρ ^ (1 - s)⁻¹, ⟨Real.rpow_pos_of_pos hρ.1 _,
        Real.rpow_lt_one hρ.1.le hρ.2 (inv_pos.2 h1s_pos)⟩, ?_⟩
      dsimp only [φ]
      exact Real.rpow_inv_rpow hρ.1.le h1s_pos.ne'
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun ρ ↦ f ρ / ρ)
  rw [himg] at hchg
  rw [hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have habs : |φ' r| = (1 - s) * r ^ (-s) :=
    abs_of_pos (mul_pos h1s_pos (Real.rpow_pos_of_pos hr_pos _))
  simp only [φ, φ', smul_eq_mul, habs]
  have hpow : r ^ (-s) / r ^ (1 - s) = r⁻¹ := by
    rw [← Real.rpow_sub hr_pos, show -s - (1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  calc
    (1 - s) * (f (r ^ (1 - s)) / r) = (1 - s) * f (r ^ (1 - s)) * r⁻¹ := by ring
    _ = (1 - s) * f (r ^ (1 - s)) * (r ^ (-s) / r ^ (1 - s)) := by rw [hpow]
    _ = (1 - s) * r ^ (-s) * (f (r ^ (1 - s)) / r ^ (1 - s)) := by ring

/-- Exact identity between the linearized radial-spherical integral and `limitYoungFuncVec`. -/
private lemma one_sub_mul_integral_toSphere_Ioo_eq_limitYoungFuncVec
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : ℝ} (hs1 : s < 1) (v : E) :
    (1 - s) * ∫ ω : Metric.sphere (0 : E) 1,
        (∫ r in Set.Ioo (0 : ℝ) 1, A (r ^ (1 - s) * |inner ℝ (ω : E) v|) / r) ∂μ.toSphere =
      limitYoungFuncVec A μ v := by
  by_cases hE : Subsingleton E
  · have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0, hA.map_zero, limitYoungFuncVec_zero A μ hA.map_zero]
  rw [not_subsingleton_iff_nontrivial] at hE
  rw [limitYoungFuncVec_eq_integral_toSphere_Ioo hA v, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact one_sub_mul_integral_Ioo_rpow_div_self (f := fun ρ ↦ A (ρ * |inner ℝ (ω : E) v|)) hs1

/-- Quantitative uniform error bound between the fractional energy density
`fracEnergyDensity A μ s u x` and `limitYoungFuncVec A μ (gradient u x)` for every
`u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C`, `x : E`, and `s ∈ (0, 1)`. -/
theorem fracEnergyDensity_toReal_sub_limitYoungFuncVec_le
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {C : ℝ} (hC : 0 ≤ C) {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu_bd : ec2Norm u ≤ ENNReal.ofReal C) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : E) :
    |(fracEnergyDensity A μ s u x).toReal - limitYoungFuncVec A μ (gradient u x)| ≤
      (A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
        (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s) := by
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
  let L : ℝ := A (C + 1)
  have hL_nn : 0 ≤ L := hA.nonneg _
  by_cases hE : Subsingleton E
  · have hconst : ∀ y : E, u y = u x := fun y ↦ congrArg u (Subsingleton.elim y x)
    have hgrad0 : gradient u x = 0 := Subsingleton.elim _ _
    have hdens0 : fracEnergyDensity A μ s u x = 0 := by
      simp [fracEnergyDensity_def, hconst, hA.map_zero]
    rw [hdens0, hgrad0, limitYoungFuncVec_zero A μ hA.map_zero]
    simp only [ENNReal.toReal_zero, sub_self, abs_zero]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hL_nn hC) ENNReal.toReal_nonneg) h1s_pos.le)
      (mul_nonneg (mul_nonneg (hA.nonneg _) ENNReal.toReal_nonneg) (div_nonneg h1s_pos.le hs0.le))
  rw [not_subsingleton_iff_nontrivial] at hE
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let g_full : E → ℝ := fun z ↦ A (|u x - u (x + z)| / ‖z‖ ^ s) * ‖z‖ ^ (-(d : ℝ))
  have hdens_shift : fracEnergyDensity A μ s u x =
      ENNReal.ofReal (1 - s) * ∫⁻ z, ENNReal.ofReal (g_full z) ∂μ := by
    rw [fracEnergyDensity_def, ← lintegral_add_left_eq_self _ x]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    have hsub : x - (x + z) = -z := by abel
    simp [g_full, d, hsub, norm_neg]
  have hsplit : ∫⁻ z, ENNReal.ofReal (g_full z) ∂μ =
      (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ) +
        ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ :=
    (lintegral_add_compl _ measurableSet_ball).symm
  have h_outer_le : ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ ≤
      ENNReal.ofReal (A (2 * C) * μ.toSphere.real Set.univ / s) := by
    have hpt : ∀ z ∈ (Metric.ball (0 : E) 1)ᶜ,
        ENNReal.ofReal (g_full z) ≤ ENNReal.ofReal (A (2 * C) * ‖z‖ ^ (-((d : ℝ) + s))) := by
      intro z hz
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
      have hzs_ge1 : 1 ≤ ‖z‖ ^ s := Real.one_le_rpow hz hs0.le
      have hzs_pos : 0 < ‖z‖ ^ s := zero_lt_one.trans_le hzs_ge1
      have hdiff_le : |u x - u (x + z)| ≤ 2 * C := by
        calc
          |u x - u (x + z)| ≤ |u x| + |u (x + z)| := abs_sub _ _
          _ ≤ C + C := add_le_add
                (by simpa [Real.norm_eq_abs] using norm_le_of_ec2Norm_le hC hu_bd x)
                (by simpa [Real.norm_eq_abs] using norm_le_of_ec2Norm_le hC hu_bd (x + z))
          _ = 2 * C := by ring
      have hA_le : A (|u x - u (x + z)| / ‖z‖ ^ s) ≤ (‖z‖ ^ s)⁻¹ * A (2 * C) := by
        have h1 := isNFunction_mul_le_of_le_one hA (inv_nonneg.2 hzs_pos.le)
          (inv_le_one_of_one_le₀ hzs_ge1) (abs_nonneg (u x - u (x + z)))
        rw [← div_eq_inv_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (hA.strictMonoOn_Ici.monotoneOn (abs_nonneg _) (mul_nonneg zero_le_two hC) hdiff_le)
          (inv_nonneg.2 hzs_pos.le))
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        g_full z ≤ ((‖z‖ ^ s)⁻¹ * A (2 * C)) * ‖z‖ ^ (-(d : ℝ)) :=
              mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hz_pos.le _)
        _ = A (2 * C) * (‖z‖ ^ (-s) * ‖z‖ ^ (-(d : ℝ))) := by
              rw [Real.rpow_neg hz_pos.le, Real.rpow_neg hz_pos.le]; ring
        _ = A (2 * C) * ‖z‖ ^ (-((d : ℝ) + s)) := by
              rw [← Real.rpow_add hz_pos, show -s + -(d : ℝ) = -((d : ℝ) + s) by ring]
    have hpolar_tail :
        ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ,
          ENNReal.ofReal (A (2 * C) * ‖z‖ ^ (-((d : ℝ) + s))) ∂μ =
        ENNReal.ofReal (A (2 * C) * μ.toSphere.real Set.univ / s) := by
      have hmeas : Measurable fun z : E ↦
          ((Metric.ball (0 : E) 1)ᶜ).indicator
            (fun w ↦ ENNReal.ofReal (A (2 * C) * ‖w‖ ^ (-((d : ℝ) + s)))) z :=
        (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_norm.pow_const _))).indicator
          measurableSet_ball.compl
      rw [← lintegral_indicator measurableSet_ball.compl,
        TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
      have hray : ∀ ω : Metric.sphere (0 : E) 1,
          (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) *
              ((Metric.ball (0 : E) 1)ᶜ).indicator
                (fun w ↦ ENNReal.ofReal (A (2 * C) * ‖w‖ ^ (-((d : ℝ) + s))))
                (r • (ω : E))) =
          ENNReal.ofReal (A (2 * C) / s) := fun ω ↦ by
        have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
        have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) *
              ((Metric.ball (0 : E) 1)ᶜ).indicator
                (fun w ↦ ENNReal.ofReal (A (2 * C) * ‖w‖ ^ (-((d : ℝ) + s))))
                (r • (ω : E)) =
            (Set.Ici (1 : ℝ)).indicator
              (fun r : ℝ ↦ ENNReal.ofReal (A (2 * C) * r ^ (-1 - s))) r := fun r hr ↦ by
          have hr_pos : 0 < r := hr
          have hnorm : ‖r • (ω : E)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
          by_cases hr1 : 1 ≤ r
          · have hmem : r • (ω : E) ∈ (Metric.ball (0 : E) 1)ᶜ := by
              rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hnorm, not_lt]
              exact hr1
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr1, hnorm,
              ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
            congr 1
            have hpow : r ^ (d - 1) * r ^ (-((d : ℝ) + s)) = r ^ (-1 - s) := by
              rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd_pos, Nat.cast_one,
                ← Real.rpow_add hr_pos]
              congr 1; ring
            calc
              r ^ (d - 1) * (A (2 * C) * r ^ (-((d : ℝ) + s)))
                  = A (2 * C) * (r ^ (d - 1) * r ^ (-((d : ℝ) + s))) := by ring
              _ = A (2 * C) * r ^ (-1 - s) := by rw [hpow]
          · have hnot : r • (ω : E) ∉ (Metric.ball (0 : E) 1)ᶜ := by
              rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hnorm, not_lt]
              exact hr1
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr1, mul_zero]
        have h_ici_ioi : Measure.restrict (volume : Measure ℝ) (Set.Ici 1) =
            Measure.restrict volume (Set.Ioi 1) := by
          rw [← Set.Ioi_union_left,
            Measure.restrict_union (Set.disjoint_singleton_right.2 (show (1 : ℝ) ∉ Set.Ioi 1 from
              lt_irrefl 1)) (measurableSet_singleton (1 : ℝ)),
            Measure.restrict_eq_zero.2 (measure_singleton (1 : ℝ)), add_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.2 (Set.Ici_subset_Ioi.2 zero_lt_one),
          h_ici_ioi]
        have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - s)) (Set.Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        have hint_mul : IntegrableOn (fun r : ℝ ↦ A (2 * C) * r ^ (-1 - s)) (Set.Ioi 1) :=
          hint_rpow.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_mul (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact mul_nonneg (hA.nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hr).le _))]
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
          Real.one_rpow, show -1 - s + 1 = -s by ring]
        field_simp [hs0.ne']
      rw [lintegral_congr fun ω ↦ hray ω, lintegral_const, Measure.real_def,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← ENNReal.ofReal_mul (div_nonneg (hA.nonneg _) hs0.le)]
      congr 1
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      ring
    exact (setLIntegral_mono' measurableSet_ball.compl hpt).trans_eq hpolar_tail
  let F_in : E → ℝ := fun z ↦
    (Metric.ball (0 : E) 1).indicator
      (fun w ↦ A (|u (x + w) - u x| / ‖w‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) z
  have hF_in_meas : Measurable F_in := by
    have hm : Measurable fun w : E ↦ A (|u (x + w) - u x| / ‖w‖ ^ s) :=
      hA.continuous.measurable.comp (((continuous_abs.comp
        ((hu_cd.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const)).measurable).div (measurable_norm.pow_const s))
    exact (hm.mul (measurable_norm.pow_const _)).indicator measurableSet_ball
  have h_en : ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ =
      ∫⁻ ω : Metric.sphere (0 : E) 1,
        (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (A (|u (x + r • (ω : E)) - u x| / r ^ s) / r)) ∂μ.toSphere := by
    have hg_eq : ∀ z : E,
        (Metric.ball (0 : E) 1).indicator (fun z ↦ ENNReal.ofReal (g_full z)) z =
          ENNReal.ofReal (F_in z) := fun z ↦ by
      by_cases hz : z ∈ Metric.ball (0 : E) 1 <;> simp [g_full, F_in, hz, abs_sub_comm]
    rw [← lintegral_indicator measurableSet_ball, lintegral_congr hg_eq]
    change ∫⁻ z, (ENNReal.ofReal ∘ F_in) z ∂μ = _
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (ENNReal.measurable_ofReal.comp hF_in_meas)]
    refine lintegral_congr fun ω ↦ ?_
    have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
    have hray : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (F_in (r • (ω : E))) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (A (|u (x + r • (ω : E)) - u x| / r ^ s) / r)) r :=
      fun r hr ↦ by
        have hr_pos : 0 < r := hr
        have hnorm : ‖r • (ω : E)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
        by_cases hr1 : r < 1
        · have hmem : r • (ω : E) ∈ Metric.ball (0 : E) 1 := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
          rw [Set.indicator_of_mem (⟨hr_pos, hr1⟩ : r ∈ Set.Ioo (0 : ℝ) 1),
            ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
          simp only [F_in, Set.indicator_of_mem hmem, hnorm]
          congr 1
          have hpow : r ^ (d - 1) * r ^ (-(d : ℝ)) = r⁻¹ := by
            rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd_pos, Nat.cast_one,
              ← Real.rpow_add hr_pos, show (d : ℝ) - 1 + -(d : ℝ) = (-1 : ℝ) by ring,
              Real.rpow_neg_one]
          calc
            r ^ (d - 1) * (A (|u (x + r • (ω : E)) - u x| / r ^ s) * r ^ (-(d : ℝ)))
                = A (|u (x + r • (ω : E)) - u x| / r ^ s) *
                    (r ^ (d - 1) * r ^ (-(d : ℝ))) := by ring
            _ = A (|u (x + r • (ω : E)) - u x| / r ^ s) / r := by rw [hpow, ← div_eq_mul_inv]
        · have hnot : r • (ω : E) ∉ Metric.ball (0 : E) 1 := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
          rw [Set.indicator_of_notMem (fun hm : r ∈ Set.Ioo 0 1 ↦ hr1 hm.2)]
          simp [F_in, Set.indicator_of_notMem hnot]
    dsimp only [Function.comp_def]
    rw [setLIntegral_congr_fun measurableSet_Ioi hray,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self]
  have h_ray_toReal : ∀ ω : Metric.sphere (0 : E) 1,
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (A (|u (x + r • (ω : E)) - u x| / r ^ s) / r)) =
      ENNReal.ofReal (∫ r in Set.Ioo (0 : ℝ) 1,
        A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) := fun ω ↦ by
    refine (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_ray_nFunction_div_r hA hC hu_cd hu_bd x (norm_eq_of_mem_sphere ω) hs1) ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact div_nonneg (hA.nonneg _) hr.1.le
  have h_sph_int : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦
      ∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) μ.toSphere := by
    refine Integrable.mono' (integrable_const (L * C / (1 - s))) ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hm_prod : Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
          ENNReal.ofReal (A (|u (x + p.2 • (p.1 : E)) - u x| / p.2 ^ s) / p.2) := by
        refine ENNReal.continuous_ofReal.measurable.comp ((hA.continuous.measurable.comp ?_).div
          measurable_snd)
        exact ((continuous_abs.comp ((hu_cd.continuous.comp
          (continuous_const.add
            (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))).sub
          continuous_const)).measurable).div (measurable_snd.pow_const s)
      have h_eq_fn : (fun ω : Metric.sphere (0 : E) 1 ↦
          ∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) =
          fun ω : Metric.sphere (0 : E) 1 ↦ (∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (A (|u (x + r • (ω : E)) - u x| / r ^ s) / r)).toReal := by
        ext ω; rw [h_ray_toReal ω, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
          fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le)]
      rw [h_eq_fn]
      exact (Measurable.lintegral_prod_right' hm_prod).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        div_nonneg (hA.nonneg _) hr.1.le)]
      calc
        ∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r
            ≤ ∫ r in Set.Ioo (0 : ℝ) 1, L * C * r ^ (-s) :=
              setIntegral_mono_on
                (integrableOn_ray_nFunction_div_r hA hC hu_cd hu_bd x
                  (norm_eq_of_mem_sphere ω) hs1)
                ((integrableOn_Ioo_zero_one_rpow (α := -s) (by linarith)).const_mul _)
                measurableSet_Ioo fun r hr ↦
                ray_nFunction_div_r_le hA hC hu_cd hu_bd x (norm_eq_of_mem_sphere ω) hr hs1
        _ = L * C / (1 - s) := by
              rw [integral_const_mul, integral_Ioo_zero_one_rpow (α := -s) (by linarith)]
              ring
  have h_inner_fin : (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ) < ∞ := by
    rw [h_en]
    simp_rw [h_ray_toReal]
    exact (lintegral_congr fun ω ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo
        fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le)]).trans_lt h_sph_int.hasFiniteIntegral.lt_top
  have h_outer_fin : (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ) < ∞ :=
    h_outer_le.trans_lt ENNReal.ofReal_lt_top
  have h_inner_eq : (1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal =
      (1 - s) * ∫ ω : Metric.sphere (0 : E) 1,
        (∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) ∂μ.toSphere := by
    rw [h_en]
    simp_rw [h_ray_toReal]
    rw [← ofReal_integral_eq_lintegral_ofReal h_sph_int
      (ae_of_all _ fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        div_nonneg (hA.nonneg _) hr.1.le),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioo
        fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le)]
  have h_outer_toReal :
      (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ).toReal ≤
        A (2 * C) * μ.toSphere.real Set.univ / s := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_outer_le
    have hnn : 0 ≤ A (2 * C) * μ.toSphere.real Set.univ / s :=
      div_nonneg (mul_nonneg (hA.nonneg _) ENNReal.toReal_nonneg) hs0.le
    rwa [ENNReal.toReal_ofReal hnn] at hle
  have h_lin_ray_bd : ∀ (ω : Metric.sphere (0 : E) 1), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r ≤ L * C * r ^ (-s) := by
    intro ω r hr
    have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
    have hgrad_le : |inner ℝ (ω : E) (gradient u x)| ≤ C := by
      calc
        |inner ℝ (ω : E) (gradient u x)| ≤ ‖(ω : E)‖ * ‖gradient u x‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖fderiv ℝ u x‖ := by rw [hω, one_mul, gradient, LinearIsometryEquiv.norm_map]
        _ ≤ C := norm_fderiv_le_of_ec2Norm_le hC hu_bd x
    have harg_le : r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)| ≤ C :=
      (mul_le_of_le_one_left (abs_nonneg _)
        (Real.rpow_le_one hr.1.le hr.2.le h1s_pos.le)).trans hgrad_le
    have hA_le := abs_nFunction_sub_le_of_le hA
      (mul_nonneg (Real.rpow_nonneg hr.1.le _) (abs_nonneg _)) harg_le le_rfl hC
    simp only [hA.map_zero, sub_zero, abs_of_nonneg (hA.nonneg _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (abs_nonneg _))] at hA_le
    calc
      A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r
          ≤ (L * (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|)) / r :=
            div_le_div_of_nonneg_right hA_le hr.1.le
      _ ≤ (L * (r ^ (1 - s) * C)) / r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgrad_le (Real.rpow_nonneg hr.1.le _)) hL_nn) hr.1.le
      _ = L * C * (r ^ (1 - s) / r) := by ring
      _ = L * C * r ^ (-s) := by
            rw [← Real.rpow_sub_one hr.1.ne', show 1 - s - 1 = -s by ring]
  have h_lin_ray_int : ∀ (ω : Metric.sphere (0 : E) 1),
      IntegrableOn (fun r : ℝ ↦ A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r)
        (Set.Ioo (0 : ℝ) 1) := by
    intro ω
    have hcont2 : ContinuousOn
        (fun r : ℝ ↦ A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r)
        (Set.Ioo (0 : ℝ) 1) := fun r hr ↦
      ((hA.continuous.continuousAt.comp
        ((Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).mul
          continuousAt_const)).div continuousAt_id hr.1.ne').continuousWithinAt
    refine ((integrableOn_Ioo_zero_one_rpow (α := -s) (by linarith)).const_mul (L * C)).mono'
      (hcont2.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (div_nonneg (hA.nonneg _) hr.1.le)]
    exact h_lin_ray_bd ω r hr
  have h_inner_diff :
      |(1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal -
        limitYoungFuncVec A μ (gradient u x)| ≤
      (L * C * μ.toSphere.real Set.univ) * (1 - s) := by
    rw [h_inner_eq, ← one_sub_mul_integral_toSphere_Ioo_eq_limitYoungFuncVec hA hs1
      (gradient u x), ← mul_sub, abs_mul, abs_of_pos h1s_pos]
    have hint2 : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦
        ∫ r in Set.Ioo (0 : ℝ) 1,
          A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r) μ.toSphere := by
      refine Integrable.mono' (integrable_const (L * C / (1 - s))) ?_
        (ae_of_all _ fun ω ↦ ?_)
      · have hm_prod2 : Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
            ENNReal.ofReal (A (p.2 ^ (1 - s) * |inner ℝ (p.1 : E) (gradient u x)|) / p.2) := by
          refine ENNReal.continuous_ofReal.measurable.comp ((hA.continuous.measurable.comp ?_).div
            measurable_snd)
          exact (measurable_snd.pow_const (1 - s)).mul (continuous_abs.comp
            ((continuous_subtype_val.comp continuous_fst).inner continuous_const)).measurable
        have h_eq_fn2 : (fun ω : Metric.sphere (0 : E) 1 ↦
            ∫ r in Set.Ioo (0 : ℝ) 1,
              A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r) =
            fun ω : Metric.sphere (0 : E) 1 ↦ (∫⁻ r in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r)).toReal := by
          ext ω
          rw [← ofReal_integral_eq_lintegral_ofReal (h_lin_ray_int ω) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact div_nonneg (hA.nonneg _) hr.1.le),
            ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
              fun r hr ↦ div_nonneg (hA.nonneg _) hr.1.le)]
        rw [h_eq_fn2]
        exact (Measurable.lintegral_prod_right' hm_prod2).ennreal_toReal.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          div_nonneg (hA.nonneg _) hr.1.le)]
        calc
          ∫ r in Set.Ioo (0 : ℝ) 1, A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r
              ≤ ∫ r in Set.Ioo (0 : ℝ) 1, L * C * r ^ (-s) :=
                setIntegral_mono_on (h_lin_ray_int ω)
                  ((integrableOn_Ioo_zero_one_rpow (α := -s) (by linarith)).const_mul _)
                  measurableSet_Ioo (h_lin_ray_bd ω)
          _ = L * C / (1 - s) := by
                rw [integral_const_mul, integral_Ioo_zero_one_rpow (α := -s) (by linarith)]
                ring
    rw [← integral_sub h_sph_int hint2]
    have h_sph_diff :
        |∫ ω : Metric.sphere (0 : E) 1,
            ((∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) -
              ∫ r in Set.Ioo (0 : ℝ) 1,
                A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r) ∂μ.toSphere| ≤
        (L * C) * μ.toSphere.real Set.univ := by
      calc
        |∫ ω : Metric.sphere (0 : E) 1,
            ((∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) -
              ∫ r in Set.Ioo (0 : ℝ) 1,
                A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r) ∂μ.toSphere|
            ≤ ∫ ω : Metric.sphere (0 : E) 1,
                |(∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) -
                  ∫ r in Set.Ioo (0 : ℝ) 1,
                    A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r| ∂μ.toSphere :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : Metric.sphere (0 : E) 1, (L * C) ∂μ.toSphere := by
              refine integral_mono (h_sph_int.sub hint2).abs (integrable_const _) fun ω ↦ ?_
              have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
              have hr1 := integrableOn_ray_nFunction_div_r hA hC hu_cd hu_bd x hω hs1
              have hr2 := h_lin_ray_int ω
              rw [← integral_sub hr1 hr2]
              calc
                |∫ r in Set.Ioo (0 : ℝ) 1,
                    (A (|u (x + r • (ω : E)) - u x| / r ^ s) / r -
                      A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r)|
                    ≤ ∫ r in Set.Ioo (0 : ℝ) 1,
                        |A (|u (x + r • (ω : E)) - u x| / r ^ s) / r -
                          A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r| :=
                      abs_integral_le_integral_abs
                _ ≤ ∫ r in Set.Ioo (0 : ℝ) 1, L * C * r ^ (1 - s) := by
                      refine setIntegral_mono_on (hr1.sub hr2).abs
                        ((integrableOn_Ioo_zero_one_rpow (by linarith)).const_mul _)
                        measurableSet_Ioo fun r hr ↦ ?_
                      rw [← sub_div, abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
                      have harg1 : |u (x + r • (ω : E)) - u x| / r ^ s ≤ C := by
                        have h1 : |u (x + r • (ω : E)) - u x| / r ^ s ≤ C * r ^ (1 - s) := by
                          rw [div_le_iff₀ (Real.rpow_pos_of_pos hr.1 s)]
                          have hlip := abs_sub_le_of_ec2Norm_le hC hu_cd hu_bd (x + r • (ω : E)) x
                          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le, hω,
                            mul_one] at hlip
                          exact hlip.trans_eq (by
                            rw [mul_assoc, ← Real.rpow_add hr.1, sub_add_cancel, Real.rpow_one])
                        exact h1.trans (mul_le_of_le_one_right hC
                          (Real.rpow_le_one hr.1.le hr.2.le h1s_pos.le))
                      have harg2 : r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)| ≤ C := by
                        have hgrad_le : |inner ℝ (ω : E) (gradient u x)| ≤ C := by
                          calc
                            |inner ℝ (ω : E) (gradient u x)| ≤ ‖(ω : E)‖ * ‖gradient u x‖ :=
                              abs_real_inner_le_norm _ _
                            _ = ‖fderiv ℝ u x‖ := by
                              rw [hω, one_mul, gradient, LinearIsometryEquiv.norm_map]
                            _ ≤ C := norm_fderiv_le_of_ec2Norm_le hC hu_bd x
                        exact (mul_le_of_le_one_left (abs_nonneg _)
                          (Real.rpow_le_one hr.1.le hr.2.le h1s_pos.le)).trans hgrad_le
                      have hA_diff := abs_nFunction_sub_le_of_le hA
                        (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le s)) harg1
                        (mul_nonneg (Real.rpow_nonneg hr.1.le _) (abs_nonneg _)) harg2
                      have htay := abs_quot_sub_linearized_le hC hu_cd hu_bd x hω hr.1 (s := s)
                      calc
                        |A (|u (x + r • (ω : E)) - u x| / r ^ s) -
                            A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|)|
                            ≤ L * (C * r ^ (2 - s)) :=
                              hA_diff.trans (mul_le_mul_of_nonneg_left htay hL_nn)
                        _ = L * C * r ^ (1 - s) * r := by
                              rw [mul_assoc (L * C), ← Real.rpow_add_one hr.1.ne',
                                show 1 - s + 1 = 2 - s by ring]
                              ring
                _ = L * C / (2 - s) := by
                      rw [integral_const_mul, integral_Ioo_zero_one_rpow (by linarith)]
                      ring
                _ ≤ L * C :=
                      div_le_self (mul_nonneg hL_nn hC) (by linarith)
        _ = (L * C) * μ.toSphere.real Set.univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
    calc
      (1 - s) *
          |∫ ω : Metric.sphere (0 : E) 1,
              ((∫ r in Set.Ioo (0 : ℝ) 1, A (|u (x + r • (ω : E)) - u x| / r ^ s) / r) -
                ∫ r in Set.Ioo (0 : ℝ) 1,
                  A (r ^ (1 - s) * |inner ℝ (ω : E) (gradient u x)|) / r) ∂μ.toSphere|
          ≤ (1 - s) * ((L * C) * μ.toSphere.real Set.univ) :=
            mul_le_mul_of_nonneg_left h_sph_diff h1s_pos.le
      _ = (L * C * μ.toSphere.real Set.univ) * (1 - s) := by ring
  have hdens_toReal : (fracEnergyDensity A μ s u x).toReal =
      (1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal +
        (1 - s) * (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ).toReal := by
    rw [hdens_shift, hsplit, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1s_pos.le,
      ENNReal.toReal_add h_inner_fin.ne h_outer_fin.ne, mul_add]
  rw [hdens_toReal]
  calc
    |(1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal +
        (1 - s) * (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ).toReal -
        limitYoungFuncVec A μ (gradient u x)|
        ≤ |(1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal -
            limitYoungFuncVec A μ (gradient u x)| +
          |(1 - s) * (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ).toReal| := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
              abs_add_le
                ((1 - s) * (∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (g_full z) ∂μ).toReal -
                  limitYoungFuncVec A μ (gradient u x))
                ((1 - s) * (∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (g_full z) ∂μ).toReal)
    _ ≤ (L * C * μ.toSphere.real Set.univ) * (1 - s) +
          (1 - s) * (A (2 * C) * μ.toSphere.real Set.univ / s) := by
          refine add_le_add h_inner_diff ?_
          rw [abs_of_nonneg (mul_nonneg h1s_pos.le ENNReal.toReal_nonneg)]
          exact mul_le_mul_of_nonneg_left h_outer_toReal h1s_pos.le
    _ = (A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s) := by dsimp [L]; ring

/-- Finiteness of `fracEnergyDensity A μ s u x` whenever `ContDiff ℝ 2 u`,
`ec2Norm u ≤ ENNReal.ofReal C`, `0 ≤ C`, and `0 < s < 1`. -/
theorem fracEnergyDensity_lt_top_of_ec2Norm_le
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {C : ℝ} (hC : 0 ≤ C) {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu_bd : ec2Norm u ≤ ENNReal.ofReal C) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : E) :
    fracEnergyDensity A μ s u x < ∞ := by
  by_cases hE : Subsingleton E
  · have hconst : ∀ y : E, u y = u x := fun y ↦ congrArg u (Subsingleton.elim y x)
    simp [fracEnergyDensity_def, hconst, hA.map_zero]
  rw [not_subsingleton_iff_nontrivial] at hE
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
  let d : ℕ := Module.finrank ℝ E
  rw [fracEnergyDensity_def, ← lintegral_add_compl (s := Metric.ball x 1) _ measurableSet_ball]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have h_inner : ∫⁻ y in Metric.ball x 1,
        ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))) ∂μ ≤
        ENNReal.ofReal (A C) *
          ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (‖x - y‖ ^ (1 - s - (d : ℝ))) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
      rw [← ENNReal.ofReal_mul (hA.nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne (x - y) 0 with hxy0 | hxy0
      · rw [sub_eq_zero.1 hxy0, sub_self, abs_zero, zero_div, hA.map_zero, zero_mul]
        exact mul_nonneg (hA.nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hnr : 0 < ‖x - y‖ := norm_pos_iff.2 hxy0
        have hlt1 : ‖x - y‖ < 1 := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
          exact hy
        have harg_le : |u x - u y| / ‖x - y‖ ^ s ≤ ‖x - y‖ ^ (1 - s) * C := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hnr s)]
          exact (abs_sub_le_of_ec2Norm_le hC hu_cd hu_bd x y).trans_eq (by
            rw [mul_comm (‖x - y‖ ^ (1 - s)), mul_assoc, ← Real.rpow_add hnr, sub_add_cancel,
              Real.rpow_one])
        have hA_le : A (|u x - u y| / ‖x - y‖ ^ s) ≤ ‖x - y‖ ^ (1 - s) * A C :=
          (hA.strictMonoOn_Ici.monotoneOn
            (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hnr.le s))
            (mul_nonneg (Real.rpow_nonneg hnr.le _) hC) harg_le).trans
            (isNFunction_mul_le_of_le_one hA (Real.rpow_nonneg hnr.le _)
              (Real.rpow_le_one hnr.le hlt1.le h1s_pos.le) hC)
        calc
          A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))
              ≤ (‖x - y‖ ^ (1 - s) * A C) * ‖x - y‖ ^ (-(d : ℝ)) :=
                mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hnr.le _)
          _ = A C * (‖x - y‖ ^ (1 - s) * ‖x - y‖ ^ (-(d : ℝ))) := by ring
          _ = A C * ‖x - y‖ ^ (1 - s - (d : ℝ)) := by
                rw [← Real.rpow_add hnr, show 1 - s + -(d : ℝ) = 1 - s - (d : ℝ) by ring]
    have hint_ball : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (1 - s - (d : ℝ)))
        (Metric.ball x 1) μ := by
      have h0 : IntegrableOn (fun z : E ↦ ‖z‖ ^ (1 - s - (d : ℝ))) (Metric.ball (0 : E) 1) μ := by
        refine integrableOn_ball_of_norm_le_rpow Module.finrank_pos (α := (d : ℝ) - (1 - s))
          (C := 1) (by linarith) ?_ (continuous_norm.measurable.pow_const _).aestronglyMeasurable
        filter_upwards with z
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul,
          show -((d : ℝ) - (1 - s)) = 1 - s - (d : ℝ) by ring]
      have hmp : MeasurePreserving (fun y : E ↦ x - y) μ μ := Measure.measurePreserving_sub_left μ x
      have hpre : (fun y : E ↦ x - y) ⁻¹' Metric.ball (0 : E) 1 = Metric.ball x 1 := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).2 h0
    refine h_inner.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (lintegral_congr fun y ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]).trans_lt
      hint_ball.hasFiniteIntegral.lt_top
  · have h_outer : ∫⁻ y in (Metric.ball x 1)ᶜ,
        ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))) ∂μ ≤
        ENNReal.ofReal (A (2 * C)) *
          ∫⁻ y in {y : E | 1 / 2 < ‖x - y‖}, ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_).trans
        (lintegral_mono_set fun y hy ↦ ?_)
      · rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
        have hnr : 0 < ‖x - y‖ := zero_lt_one.trans_le hy
        have hnrs : 1 ≤ ‖x - y‖ ^ s := Real.one_le_rpow hy hs0.le
        have hdiff_le : |u x - u y| ≤ 2 * C := by
          calc
            |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
            _ ≤ C + C := add_le_add
                  (by simpa [Real.norm_eq_abs] using norm_le_of_ec2Norm_le hC hu_bd x)
                  (by simpa [Real.norm_eq_abs] using norm_le_of_ec2Norm_le hC hu_bd y)
            _ = 2 * C := by ring
        have hA_le : A (|u x - u y| / ‖x - y‖ ^ s) ≤ (‖x - y‖ ^ s)⁻¹ * A (2 * C) := by
          have h1 := isNFunction_mul_le_of_le_one hA (inv_nonneg.2 (zero_lt_one.trans_le hnrs).le)
            (inv_le_one_of_one_le₀ hnrs) (abs_nonneg (u x - u y))
          rw [← div_eq_inv_mul] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (hA.strictMonoOn_Ici.monotoneOn (abs_nonneg _) (mul_nonneg zero_le_two hC) hdiff_le)
            (inv_nonneg.2 (zero_lt_one.trans_le hnrs).le))
        rw [← ENNReal.ofReal_mul (hA.nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))
              ≤ ((‖x - y‖ ^ s)⁻¹ * A (2 * C)) * ‖x - y‖ ^ (-(d : ℝ)) :=
                mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hnr.le _)
          _ = A (2 * C) * (‖x - y‖ ^ (-s) * ‖x - y‖ ^ (-(d : ℝ))) := by
                rw [Real.rpow_neg hnr.le, Real.rpow_neg hnr.le]; ring
          _ = A (2 * C) * ‖x - y‖ ^ (-((d : ℝ) + s)) := by
                rw [← Real.rpow_add hnr, show -s + -(d : ℝ) = -((d : ℝ) + s) by ring]
      · rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
        exact show (1 : ℝ) / 2 < ‖x - y‖ by linarith
    refine h_outer.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hshift : ∫⁻ y in {y : E | 1 / 2 < ‖x - y‖},
        ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) ∂μ =
        ∫⁻ z in {z : E | 1 / 2 < ‖z‖}, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) ∂μ := by
      have hmp : MeasurePreserving (fun y : E ↦ x - y) μ μ := Measure.measurePreserving_sub_left μ x
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
        (fun z : E ↦ ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s)))) {z : E | 1 / 2 < ‖z‖}
    rw [hshift]
    exact (Measure.setLIntegral_ofReal_norm_rpow_neg_le μ (s := (d : ℝ) + s) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2)).trans_lt
      (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)

/-- Local uniform bound on `Metric.ball 0 R` between `fracEnergy A μ s` and
`limitEnergyClassical A μ` for any `u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C`. -/
theorem setLIntegral_fracEnergyDensity_toReal_sub_le
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {C : ℝ} (hC : 0 ≤ C) {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu_bd : ec2Norm u ≤ ENNReal.ofReal C) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (R : ℝ) :
    |(∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ s u x ∂μ).toReal -
        ∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient u x) ∂μ| ≤
      μ.real (Metric.ball (0 : E) R) *
        ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s)) := by
  let ε : ℝ := (A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
    (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s)
  have hint_lim : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient u x))
      (Metric.ball (0 : E) R) μ := by
    have hcont : Continuous fun x : E ↦ limitYoungFuncVec A μ (gradient u x) :=
      (limitYoungFuncVec_continuous hA).comp
        (hu_cd.continuous_gradient (by decide : (2 : WithTop ℕ∞) ≠ 0))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have h_pt_bd : ∀ x : E, (fracEnergyDensity A μ s u x).toReal ≤
      limitYoungFuncVec A μ (gradient u x) + ε := fun x ↦ by
    have h := fracEnergyDensity_toReal_sub_limitYoungFuncVec_le (μ := μ)
      hA hC hu_cd hu_bd hs0 hs1 x
    have hab := le_abs_self
      ((fracEnergyDensity A μ s u x).toReal - limitYoungFuncVec A μ (gradient u x))
    linarith
  have h_dens_meas : AEMeasurable (fun x : E ↦ fracEnergyDensity A μ s u x)
      (μ.restrict (Metric.ball (0 : E) R)) := by
    simp_rw [fracEnergyDensity_def A μ s u]
    have hm_prod : Measurable fun p : E × E ↦
        ENNReal.ofReal (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) *
          ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ))) := by
      refine ENNReal.continuous_ofReal.measurable.comp ((hA.continuous.measurable.comp ?_).mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _))
      exact ((continuous_abs.comp ((hu_cd.continuous.comp continuous_fst).sub
        (hu_cd.continuous.comp continuous_snd))).measurable).div
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const s)
    exact (Measurable.const_mul (Measurable.lintegral_prod_right' hm_prod) _).aemeasurable
  have hint_dens : IntegrableOn (fun x : E ↦ (fracEnergyDensity A μ s u x).toReal)
      (Metric.ball (0 : E) R) μ := by
    refine (hint_lim.add (integrableOn_const measure_ball_lt_top.ne (C := ε))).mono'
      h_dens_meas.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact h_pt_bd x
  have h_toReal_eq : (∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ s u x ∂μ).toReal =
      ∫ x in Metric.ball (0 : E) R, (fracEnergyDensity A μ s u x).toReal ∂μ :=
    (integral_toReal h_dens_meas
      (ae_of_all _ fun x ↦ fracEnergyDensity_lt_top_of_ec2Norm_le hA hC hu_cd hu_bd hs0 hs1 x)).symm
  rw [h_toReal_eq, ← integral_sub hint_dens hint_lim]
  calc
    |∫ x in Metric.ball (0 : E) R,
        ((fracEnergyDensity A μ s u x).toReal - limitYoungFuncVec A μ (gradient u x)) ∂μ|
        ≤ ∫ x in Metric.ball (0 : E) R,
            |(fracEnergyDensity A μ s u x).toReal - limitYoungFuncVec A μ (gradient u x)| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _ in Metric.ball (0 : E) R, ε ∂μ :=
          setIntegral_mono_on (hint_dens.sub hint_lim).abs
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun x _ ↦
            fracEnergyDensity_toReal_sub_limitYoungFuncVec_le hA hC hu_cd hu_bd hs0 hs1 x
    _ = μ.real (Metric.ball (0 : E) R) * ε := by rw [setIntegral_const, smul_eq_mul]

/-- **Remark (`CFBS_arxiv.tex`, lines 591–597)**: sequential convergence on `Metric.ball 0 R` along
$C^2$-bounded sequences whose gradients converge pointwise on `Metric.ball 0 R`. -/
theorem tendsto_setLIntegral_fracEnergyDensity_seq
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {C : ℝ} (hC : 0 ≤ C) {u_seq : ℕ → E → ℝ} (hu_cd : ∀ k, ContDiff ℝ 2 (u_seq k))
    (hu_bd : ∀ k, ec2Norm (u_seq k) ≤ ENNReal.ofReal C) {u : E → ℝ}
    (hu_grad_cont : Continuous (gradient u)) {R : ℝ}
    (hu_grad_tend : ∀ x ∈ Metric.ball (0 : E) R,
      Tendsto (fun k ↦ gradient (u_seq k) x) atTop (𝓝 (gradient u x)))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ ∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ (s k) (u_seq k) x ∂μ)
      atTop
      (𝓝 (∫⁻ x in Metric.ball (0 : E) R,
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ)) := by
  by_cases hE : Subsingleton E
  · have h_seq0 : ∀ k (y z : E), u_seq k y - u_seq k z = 0 := fun k y z ↦
      sub_eq_zero.2 (congrArg (u_seq k) (Subsingleton.elim y z))
    have h_g0 : ∀ x : E, gradient u x = 0 := fun x ↦ Subsingleton.elim _ _
    have h_lhs0 : ∀ k, ∫⁻ x in Metric.ball (0 : E) R,
        fracEnergyDensity A μ (s k) (u_seq k) x ∂μ = 0 := fun k ↦ by
      simp [fracEnergyDensity_def, h_seq0, hA.map_zero]
    simp [h_lhs0, h_g0, limitYoungFuncVec_zero A μ hA.map_zero]
  rw [not_subsingleton_iff_nontrivial] at hE
  let L_lim : ℝ := ∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient u x) ∂μ
  have hint_lim : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient u x))
      (Metric.ball (0 : E) R) μ :=
    (((limitYoungFuncVec_continuous hA).comp hu_grad_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have h_rhs_eq : (∫⁻ x in Metric.ball (0 : E) R,
      ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ) = ENNReal.ofReal L_lim :=
    (ofReal_integral_eq_lintegral_ofReal hint_lim
      (ae_of_all _ fun x ↦ limitYoungFuncVec_nonneg hA μ _)).symm
  have h_dct : Tendsto (fun k ↦ ∫ x in Metric.ball (0 : E) R,
      limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ) atTop (𝓝 L_lim) := by
    let w₀ : E := Classical.choose (exists_ne (0 : E))
    have hw₀ : w₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : E))
    let B_dom : ℝ := limitYoungFunc A μ (‖w₀‖⁻¹ • w₀) C
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne (C := B_dom)) ?_
    · filter_upwards with k
      exact ((limitYoungFuncVec_continuous hA).comp
        (ContDiff.continuous_gradient (hu_cd k) (by decide))).aestronglyMeasurable
    · filter_upwards with k
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_of_nonneg (limitYoungFuncVec_nonneg hA μ _)]
      dsimp only [B_dom]
      have he : ‖‖w₀‖⁻¹ • w₀‖ = 1 := by simp [norm_smul, hw₀]
      rw [limitYoungFuncVec_eq_limitYoungFunc hA he]
      have hgrad_le : ‖gradient (u_seq k) x‖ ≤ C := by
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_ec2Norm_le hC (hu_bd k) x
      exact (isNFunction_limitYoungFunc hA he).strictMonoOn_Ici.monotoneOn
        (norm_nonneg _) hC hgrad_le
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (limitYoungFuncVec_continuous hA).continuousAt.tendsto.comp (hu_grad_tend x hx)
  let ε : ℕ → ℝ := fun k ↦ μ.real (Metric.ball (0 : E) R) *
    ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s k) +
      (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s k) / s k))
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1s : Tendsto (fun k ↦ 1 - s k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs_tend
    have hdiv : Tendsto (fun k ↦ (1 - s k) / s k) atTop (𝓝 0) := by
      simpa [Pi.div_def] using h1s.div hs_tend one_ne_zero
    have hinner : Tendsto (fun k ↦
        (A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s k) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s k) / s k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul h1s).add (tendsto_const_nhds.mul hdiv)
    simpa [ε] using tendsto_const_nhds.mul hinner
  have h_toReal_tend : Tendsto (fun k ↦
      (∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ (s k) (u_seq k) x ∂μ).toReal)
      atTop (𝓝 L_lim) := by
    rw [Metric.tendsto_atTop] at h_dct hε_tend ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := h_dct (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := hε_tend (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := setLIntegral_fracEnergyDensity_toReal_sub_le (μ := μ) hA hC (hu_cd k) (hu_bd k)
      (hs0 k) (hs1 k) R
    have h2 : |ε k| < δ / 2 := by simpa [Real.dist_eq] using hN₂ k ((le_max_right N₁ N₂).trans hk)
    have h3 : |(∫ x in Metric.ball (0 : E) R,
        limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ) - L_lim| < δ / 2 := by
      simpa [Real.dist_eq] using hN₁ k ((le_max_left N₁ N₂).trans hk)
    calc
      |(∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ (s k) (u_seq k) x ∂μ).toReal - L_lim|
          ≤ |(∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ (s k) (u_seq k) x ∂μ).toReal -
              ∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ| +
            |(∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ) -
              L_lim| := abs_sub_le _ _ _
      _ ≤ ε k + |(∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ) -
            L_lim| := by gcongr
      _ ≤ |ε k| + |(∫ x in Metric.ball (0 : E) R, limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ) -
            L_lim| := by gcongr; exact le_abs_self _
      _ < δ / 2 + δ / 2 := add_lt_add h2 h3
      _ = δ := add_halves δ
  rw [h_rhs_eq]
  have h_fin_ev : ∀ k,
      (∫⁻ x in Metric.ball (0 : E) R, fracEnergyDensity A μ (s k) (u_seq k) x ∂μ) ≠ ∞ := by
    intro k
    have hL_nn : 0 ≤ A (C + 1) := hA.nonneg _
    have h1sk_pos : 0 < 1 - s k := sub_pos.2 (hs1 k)
    have hsk_pos : 0 < s k := hs0 k
    have h_bd_k : ∀ x : E, fracEnergyDensity A μ (s k) (u_seq k) x ≤
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient (u_seq k) x) +
          ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s k) +
            (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s k) / s k))) := fun x ↦ by
      have h_ne := (fracEnergyDensity_lt_top_of_ec2Norm_le (μ := μ) hA hC (hu_cd k) (hu_bd k)
        (hs0 k) (hs1 k) x).ne
      rw [← ENNReal.ofReal_toReal h_ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub := fracEnergyDensity_toReal_sub_limitYoungFuncVec_le (μ := μ)
        hA hC (hu_cd k) (hu_bd k) (hs0 k) (hs1 k) x
      linarith [le_abs_self ((fracEnergyDensity A μ (s k) (u_seq k) x).toReal -
        limitYoungFuncVec A μ (gradient (u_seq k) x))]
    have hint_k : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient (u_seq k) x) +
        ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s k) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s k) / s k)))
        (Metric.ball (0 : E) R) μ :=
      ((((limitYoungFuncVec_continuous hA).comp
        (ContDiff.continuous_gradient (hu_cd k) (by decide))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall).add
        (integrableOn_const measure_ball_lt_top.ne)
    refine ((setLIntegral_mono' measurableSet_ball fun x _ ↦ h_bd_k x).trans_lt ?_).ne
    exact (lintegral_congr fun x ↦ by
      dsimp only
      exact (Real.eNorm_of_nonneg (add_nonneg (limitYoungFuncVec_nonneg hA μ _)
        (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL_nn hC) ENNReal.toReal_nonneg)
          h1sk_pos.le) (mul_nonneg (mul_nonneg (hA.nonneg _) ENNReal.toReal_nonneg)
          (div_nonneg h1sk_pos.le hsk_pos.le))))).symm).trans_lt hint_k.hasFiniteIntegral.lt_top
  refine (ENNReal.tendsto_ofReal h_toReal_tend).congr fun k ↦ ?_
  exact ENNReal.ofReal_toReal (h_fin_ev k)

/-- **Uniform convergence on $C^2$-bounded sets with uniform support (`CFBS_arxiv.tex`,
`Lemma \ref{lema.converg.unif}`, lines 516–589)**:
for any $N$-function `A`, `R > 0`, and `C ≥ 0`, `fracEnergy A μ s u → limitEnergyClassical A μ u`
as `s → 𝓝[<] 1`, uniformly over all `u ∈ C^2(E)` with `ec2Norm u ≤ ENNReal.ofReal C` and
`tsupport u ⊆ Metric.closedBall 0 R`. -/
theorem tendsto_fracEnergy_limitEnergyClassical_of_ec2Norm_le
    [BorelSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[<] 1,
      ∀ u ∈ {u : E → ℝ | ContDiff ℝ 2 u ∧ ec2Norm u ≤ ENNReal.ofReal C ∧
        tsupport u ⊆ Metric.closedBall (0 : E) R},
        |(fracEnergy A μ s u).toReal - (limitEnergyClassical A μ u).toReal| < δ ∧
          fracEnergy A μ s u < ∞ := by
  intro δ hδ
  by_cases hE : Subsingleton E
  · filter_upwards [self_mem_nhdsWithin] with s _ u _
    have hconst : ∀ y z : E, u y - u z = 0 := fun y z ↦
      sub_eq_zero.2 (congrArg u (Subsingleton.elim y z))
    have hgrad : ∀ z : E, gradient u z = 0 := fun z ↦ Subsingleton.elim _ _
    have hfe : fracEnergy A μ s u = 0 := by
      simp [fracEnergy_def, fracEnergyDensity_def, hconst, hA.map_zero]
    have hle : limitEnergyClassical A μ u = 0 := by
      simp [limitEnergyClassical_def, hgrad, limitYoungFuncVec_zero A μ hA.map_zero]
    rw [hfe, hle]; exact ⟨by simpa using hδ, ENNReal.zero_lt_top⟩
  rw [not_subsingleton_iff_nontrivial] at hE
  let d : ℕ := Module.finrank ℝ E
  let M_R : ℝ := max 1 R⁻¹
  have hMR_ge1 : 1 ≤ M_R := le_max_left 1 R⁻¹
  let K_tail : ℝ := (2 : ℝ) ^ ((d : ℝ) + 1) *
    μ.real (Metric.closedBall (0 : E) R) * A (M_R * C) *
    (∫⁻ x in {x : E | 2 * R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ).toReal
  have hK_tail_nn : 0 ≤ K_tail :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg)
      (hA.nonneg _)) ENNReal.toReal_nonneg
  have htail_fin :
      (∫⁻ x in {x : E | 2 * R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ) < ∞ :=
    (Measure.setLIntegral_ofReal_norm_rpow_neg_le μ (s := (d : ℝ) + 1 / 2) (by linarith)
      (by positivity)).trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  let B_err : ℝ → ℝ := fun s ↦
    μ.real (Metric.ball (0 : E) (2 * R)) *
      ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
        (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s)) +
    K_tail * (1 - s)
  have hB_tend : Tendsto B_err (𝓝[<] 1) (𝓝 0) := by
    have h1s : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuousWithinAt_id (x := (1 : ℝ)) (s := Set.Iio 1))
    have hdiv : Tendsto (fun s : ℝ ↦ (1 - s) / s) (𝓝[<] 1) (𝓝 0) := by
      simpa [Pi.div_def] using Tendsto.div h1s
        (continuousWithinAt_id (x := (1 : ℝ)) (s := Set.Iio 1)) one_ne_zero
    have h1 : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball (0 : E) (2 * R)) *
        ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s))) (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul h1s).add (tendsto_const_nhds.mul hdiv))
    have h2 : Tendsto (fun s : ℝ ↦ K_tail * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h1s
    simpa [B_err] using h1.add h2
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) / 2 < 1),
    hB_tend.eventually (gt_mem_nhds hδ)] with s hs hB u hu
  rcases hu with ⟨hu_cd, hu_bd, hu_supp⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hs1 : s < 1 := hs.2
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
  have h_lim_split : limitEnergyClassical A μ u =
      ∫⁻ x in Metric.ball (0 : E) (2 * R),
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ := by
    rw [limitEnergyClassical_def,
      ← lintegral_add_compl (s := Metric.ball (0 : E) (2 * R)) _ measurableSet_ball]
    suffices h0 : ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ,
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x)) ∂μ = 0 by
      rw [h0, add_zero]
    refine setLIntegral_eq_zero measurableSet_ball.compl fun x hx ↦ ?_
    have hnot : x ∉ tsupport u := fun hm ↦ hx (by
      have hb := hu_supp hm
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      rw [Metric.mem_ball, dist_zero_right]
      linarith)
    have hgrad0 : gradient u x = 0 := by
      have hfd0 : fderiv ℝ u x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot
      simp [gradient, hfd0]
    simp [hgrad0, limitYoungFuncVec_zero A μ hA.map_zero]
  have hint_lim_ball : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient u x))
      (Metric.ball (0 : E) (2 * R)) μ :=
    ((((limitYoungFuncVec_continuous hA).comp
      (hu_cd.continuous_gradient
        (by decide : (2 : WithTop ℕ∞) ≠ 0))).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
  have h_lim_fin : limitEnergyClassical A μ u < ∞ := by
    rw [h_lim_split]
    exact (lintegral_congr fun x ↦ by
      dsimp only
      exact (Real.eNorm_of_nonneg (limitYoungFuncVec_nonneg hA μ _)).symm).trans_lt
      hint_lim_ball.hasFiniteIntegral.lt_top
  have h_tail_dens : ∀ x ∈ (Metric.ball (0 : E) (2 * R))ᶜ,
      fracEnergyDensity A μ s u x ≤
        ENNReal.ofReal ((1 - s) * (2 : ℝ) ^ ((d : ℝ) + 1) *
          μ.real (Metric.closedBall (0 : E) R) * A (M_R * C)) *
        ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) := by
    intro x hx
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_not_supp : x ∉ tsupport u := fun hm ↦ by
      have hb := hu_supp hm
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith
    have hux0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
    rw [fracEnergyDensity_def]
    have h_inner_y : ∫⁻ y,
        ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 1) *
          μ.real (Metric.closedBall (0 : E) R) * A (M_R * C) *
          ‖x‖ ^ (-((d : ℝ) + 1 / 2))) := by
      have h_pt_y : ∀ y : E,
          ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))) ≤
          (Metric.closedBall (0 : E) R).indicator
            (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 1) *
              A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2)))) y := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : E) R
        · rw [Set.indicator_of_mem hy]
          refine ENNReal.ofReal_le_ofReal ?_
          have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
            have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
            linarith
          have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
          have huy_le : |u y| ≤ C := by
            simpa [Real.norm_eq_abs] using norm_le_of_ec2Norm_le hC hu_bd y
          have hA_bound : A (|u x - u y| / ‖x - y‖ ^ s) ≤
              (‖x‖ / 2) ^ (-(1 / 2 : ℝ)) * A (M_R * C) := by
            rw [hux0, zero_sub, abs_neg]
            rcases le_or_gt 2 ‖x‖ with hx2 | hx2
            · have hx_half_ge1 : 1 ≤ ‖x‖ / 2 := by linarith
              have hx_half_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
              have hα_le1 : (‖x‖ / 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hx_half_ge1 (by norm_num)
              have hxys_ge : (‖x‖ / 2) ^ (1 / 2 : ℝ) ≤ ‖x - y‖ ^ s :=
                (Real.rpow_le_rpow_of_exponent_le hx_half_ge1 hs.1.le).trans
                  (Real.rpow_le_rpow hx_half_pos.le hxy_ge hs0.le)
              have harg_le : |u y| / ‖x - y‖ ^ s ≤ (‖x‖ / 2) ^ (-(1 / 2 : ℝ)) * (M_R * C) := by
                rw [Real.rpow_neg hx_half_pos.le, inv_mul_eq_div,
                  div_le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos s)
                    (Real.rpow_pos_of_pos hx_half_pos _)]
                calc
                  |u y| * (‖x‖ / 2) ^ (1 / 2 : ℝ)
                      ≤ (1 * C) * ‖x - y‖ ^ s :=
                        mul_le_mul (by linarith) hxys_ge (Real.rpow_nonneg hx_half_pos.le _)
                          (by linarith)
                  _ ≤ (M_R * C) * ‖x - y‖ ^ s := by gcongr
              exact (hA.strictMonoOn_Ici.monotoneOn
                (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hxy_pos.le s))
                (mul_nonneg (Real.rpow_nonneg hx_half_pos.le _) (mul_nonneg (by linarith) hC))
                harg_le).trans
                (isNFunction_mul_le_of_le_one hA (Real.rpow_nonneg hx_half_pos.le _) hα_le1
                  (mul_nonneg (by linarith) hC))
            · have hx_half_lt1 : ‖x‖ / 2 < 1 := by linarith
              have hx_half_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
              have hα_ge1 : 1 ≤ (‖x‖ / 2) ^ (-(1 / 2 : ℝ)) :=
                Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_half_pos hx_half_lt1.le
                  (by norm_num)
              have hxy_ge_R : R ≤ ‖x - y‖ := by linarith
              have hxys_ge : M_R⁻¹ ≤ ‖x - y‖ ^ s := by
                rcases le_or_gt 1 R with hR1 | hR1
                · have hMR1 : M_R = 1 := max_eq_left ((inv_le_one₀ hR).2 hR1)
                  rw [hMR1, inv_one]
                  exact Real.one_le_rpow (hR1.trans hxy_ge_R) hs0.le
                · have hMR_inv : M_R⁻¹ = R := by
                    have hMR : M_R = R⁻¹ := max_eq_right ((one_le_inv₀ hR).2 hR1.le)
                    rw [hMR, inv_inv]
                  rw [hMR_inv]
                  calc
                    R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
                    _ ≤ R ^ s := Real.rpow_le_rpow_of_exponent_ge hR hR1.le hs1.le
                    _ ≤ ‖x - y‖ ^ s := Real.rpow_le_rpow hR.le hxy_ge_R hs0.le
              have harg_le : |u y| / ‖x - y‖ ^ s ≤ M_R * C := by
                rw [div_le_iff₀ (Real.rpow_pos_of_pos hxy_pos s)]
                calc
                  |u y| ≤ C := huy_le
                  _ = (M_R * C) * M_R⁻¹ := by
                        have hMR_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one hMR_ge1
                        field_simp [hMR_pos.ne']
                  _ ≤ (M_R * C) * ‖x - y‖ ^ s :=
                        mul_le_mul_of_nonneg_left hxys_ge (mul_nonneg (by linarith) hC)
              calc
                A (|u y| / ‖x - y‖ ^ s) ≤ A (M_R * C) :=
                  hA.strictMonoOn_Ici.monotoneOn
                    (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hxy_pos.le s))
                    (mul_nonneg (by linarith) hC) harg_le
                _ = 1 * A (M_R * C) := (one_mul _).symm
                _ ≤ (‖x‖ / 2) ^ (-(1 / 2 : ℝ)) * A (M_R * C) :=
                  mul_le_mul_of_nonneg_right hα_ge1 (hA.nonneg _)
          have hnorm_negd : ‖x - y‖ ^ (-(d : ℝ)) ≤ (‖x‖ / 2) ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hxy_ge
              (neg_nonpos.2 (Nat.cast_nonneg d))
          calc
            A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))
                ≤ ((‖x‖ / 2) ^ (-(1 / 2 : ℝ)) * A (M_R * C)) * (‖x‖ / 2) ^ (-(d : ℝ)) :=
                  mul_le_mul hA_bound hnorm_negd (Real.rpow_nonneg hxy_pos.le _)
                    (mul_nonneg (Real.rpow_nonneg (half_pos hx_pos).le _) (hA.nonneg _))
            _ = A (M_R * C) * ((‖x‖ / 2) ^ (-(1 / 2 : ℝ)) * (‖x‖ / 2) ^ (-(d : ℝ))) := by ring
            _ = A (M_R * C) * (‖x‖ / 2) ^ (-((d : ℝ) + 1 / 2)) := by
                  rw [← Real.rpow_add (half_pos hx_pos),
                    show -(1 / 2 : ℝ) + -(d : ℝ) = -((d : ℝ) + 1 / 2) by ring]
            _ = A (M_R * C) * ((2 : ℝ) ^ ((d : ℝ) + 1 / 2) * ‖x‖ ^ (-((d : ℝ) + 1 / 2))) := by
                  rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.2 zero_le_two),
                    Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
                  ring
            _ ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2)) := by
                  have h2_le : (2 : ℝ) ^ ((d : ℝ) + 1 / 2) ≤ (2 : ℝ) ^ ((d : ℝ) + 1) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  have hnonneg : 0 ≤ A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2)) :=
                    mul_nonneg (hA.nonneg _) (Real.rpow_nonneg hx_pos.le _)
                  calc
                    A (M_R * C) * ((2 : ℝ) ^ ((d : ℝ) + 1 / 2) * ‖x‖ ^ (-((d : ℝ) + 1 / 2)))
                        = (2 : ℝ) ^ ((d : ℝ) + 1 / 2) *
                            (A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2))) := by ring
                    _ ≤ (2 : ℝ) ^ ((d : ℝ) + 1) *
                          (A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2))) :=
                          mul_le_mul_of_nonneg_right h2_le hnonneg
                    _ = (2 : ℝ) ^ ((d : ℝ) + 1) * A (M_R * C) *
                          ‖x‖ ^ (-((d : ℝ) + 1 / 2)) := by ring
        · have hy_not : y ∉ tsupport u := fun hm ↦ hy (hu_supp hm)
          have huy0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy_not
          simp [hux0, huy0, hA.map_zero, Set.indicator_of_notMem hy]
      calc
        ∫⁻ y, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) * ‖x - y‖ ^ (-(d : ℝ))) ∂μ
            ≤ ∫⁻ y, (Metric.closedBall (0 : E) R).indicator
                (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 1) *
                  A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2)))) y ∂μ :=
              lintegral_mono h_pt_y
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 1) *
              A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2))) *
              μ (Metric.closedBall (0 : E) R) :=
              lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 1) *
              μ.real (Metric.closedBall (0 : E) R) * A (M_R * C) *
              ‖x‖ ^ (-((d : ℝ) + 1 / 2))) := by
              have h1_nn : 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * A (M_R * C) *
                  ‖x‖ ^ (-((d : ℝ) + 1 / 2)) :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hA.nonneg _))
                  (Real.rpow_nonneg hx_pos.le _)
              rw [Measure.real_def, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
                ← ENNReal.ofReal_mul h1_nn]
              congr 1; rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring
    have h2_nn : 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * μ.real (Metric.closedBall (0 : E) R) *
        A (M_R * C) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) (hA.nonneg _)
    have h_prod_eq : (1 - s) * (2 ^ ((d : ℝ) + 1) * μ.real (Metric.closedBall (0 : E) R) *
        A (M_R * C) * ‖x‖ ^ (-((d : ℝ) + 1 / 2))) =
        ((1 - s) * 2 ^ ((d : ℝ) + 1) * μ.real (Metric.closedBall (0 : E) R) * A (M_R * C)) *
        ‖x‖ ^ (-((d : ℝ) + 1 / 2)) := by ring
    refine (mul_le_mul_of_nonneg_left h_inner_y zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul h1s_pos.le, h_prod_eq]
    exact ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg h1s_pos.le
      (Real.rpow_nonneg zero_le_two _)) ENNReal.toReal_nonneg) (hA.nonneg _))
  have h_tail_int :
      ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ ≤
        ENNReal.ofReal (K_tail * (1 - s)) := by
    have hset_eq : (Metric.ball (0 : E) (2 * R))ᶜ = {x : E | 2 * R ≤ ‖x‖} := by
      ext x; simp [Metric.mem_ball, dist_zero_right]
    have hset_sub : (Metric.ball (0 : E) (2 * R))ᶜ ⊆ {x : E | 2 * R < ‖x‖} ∪
        Metric.sphere (0 : E) (2 * R) := fun x hx ↦ by
      rw [hset_eq] at hx
      rcases lt_or_eq_of_le (show 2 * R ≤ ‖x‖ from hx) with hgt | heq
      · exact Or.inl hgt
      · exact Or.inr (by simp [heq.symm])
    have hsphere_null : μ (Metric.sphere (0 : E) (2 * R)) = 0 :=
      Measure.addHaar_sphere μ (0 : E) (2 * R)
    have hlint_eq :
        (∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ,
          ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ) =
        ∫⁻ x in {x : E | 2 * R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ := by
      refine le_antisymm ?_ (lintegral_mono_set fun x hx ↦ by
        rw [hset_eq]; exact le_of_lt (show 2 * R < ‖x‖ from hx))
      calc
        ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ
            ≤ ∫⁻ x in {x : E | 2 * R < ‖x‖} ∪ Metric.sphere (0 : E) (2 * R),
                ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ := lintegral_mono_set hset_sub
        _ ≤ (∫⁻ x in {x : E | 2 * R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ) +
              ∫⁻ x in Metric.sphere (0 : E) (2 * R),
                ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ := lintegral_union_le _ _ _
        _ = ∫⁻ x in {x : E | 2 * R < ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ := by
              rw [Measure.restrict_eq_zero.2 hsphere_null, lintegral_zero_measure, add_zero]
    have hpref_nn : 0 ≤ (1 - s) * (2 : ℝ) ^ ((d : ℝ) + 1) *
        μ.real (Metric.closedBall (0 : E) R) * A (M_R * C) :=
      mul_nonneg (mul_nonneg (mul_nonneg h1s_pos.le (Real.rpow_nonneg zero_le_two _))
        ENNReal.toReal_nonneg) (hA.nonneg _)
    calc
      ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ
          ≤ ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ,
              ENNReal.ofReal ((1 - s) * (2 : ℝ) ^ ((d : ℝ) + 1) *
                μ.real (Metric.closedBall (0 : E) R) * A (M_R * C)) *
              ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ :=
            setLIntegral_mono' measurableSet_ball.compl h_tail_dens
      _ = ENNReal.ofReal ((1 - s) * (2 : ℝ) ^ ((d : ℝ) + 1) *
            μ.real (Metric.closedBall (0 : E) R) * A (M_R * C)) *
            ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ,
              ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((1 - s) * (2 : ℝ) ^ ((d : ℝ) + 1) *
            μ.real (Metric.closedBall (0 : E) R) * A (M_R * C)) *
            ENNReal.ofReal (∫⁻ x in {x : E | 2 * R < ‖x‖},
              ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1 / 2))) ∂μ).toReal := by
            rw [hlint_eq, ENNReal.ofReal_toReal htail_fin.ne]
      _ = ENNReal.ofReal (K_tail * (1 - s)) := by
            rw [← ENNReal.ofReal_mul hpref_nn]
            congr 1; dsimp [K_tail, d]; ring
  have h_inner_bd := setLIntegral_fracEnergyDensity_toReal_sub_le (μ := μ)
    hA hC hu_cd hu_bd hs0 hs1 (2 * R)
  have h_inner_fin : (∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ) < ∞ := by
    have hL_nn : 0 ≤ A (C + 1) := hA.nonneg _
    have h_bd_x : ∀ x : E, fracEnergyDensity A μ s u x ≤
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient u x) +
          ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
            (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s))) := fun x ↦ by
      have h_ne := (fracEnergyDensity_lt_top_of_ec2Norm_le (μ := μ) hA hC hu_cd hu_bd hs0 hs1 x).ne
      rw [← ENNReal.ofReal_toReal h_ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub := fracEnergyDensity_toReal_sub_limitYoungFuncVec_le (μ := μ)
        hA hC hu_cd hu_bd hs0 hs1 x
      linarith [le_abs_self ((fracEnergyDensity A μ s u x).toReal -
        limitYoungFuncVec A μ (gradient u x))]
    have hint_sum : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient u x) +
        ((A (C + 1) * C * μ.toSphere.real Set.univ) * (1 - s) +
          (A (2 * C) * μ.toSphere.real Set.univ) * ((1 - s) / s)))
        (Metric.ball (0 : E) (2 * R)) μ :=
      hint_lim_ball.add (integrableOn_const measure_ball_lt_top.ne)
    exact (setLIntegral_mono' measurableSet_ball fun x _ ↦ h_bd_x x).trans_lt
      ((lintegral_congr fun x ↦ by
        dsimp only
        exact (Real.eNorm_of_nonneg (add_nonneg (limitYoungFuncVec_nonneg hA μ _)
          (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL_nn hC) ENNReal.toReal_nonneg)
            h1s_pos.le) (mul_nonneg (mul_nonneg (hA.nonneg _) ENNReal.toReal_nonneg)
            (div_nonneg h1s_pos.le hs0.le))))).symm).trans_lt hint_sum.hasFiniteIntegral.lt_top)
  have h_fe_split : fracEnergy A μ s u =
      (∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ) +
        ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ := by
    rw [fracEnergy_def,
      ← lintegral_add_compl (s := Metric.ball (0 : E) (2 * R)) _ measurableSet_ball]
  have h_fe_fin : fracEnergy A μ s u < ∞ := by
    rw [h_fe_split]
    exact ENNReal.add_lt_top.2 ⟨h_inner_fin, h_tail_int.trans_lt ENNReal.ofReal_lt_top⟩
  have h_lim_toReal : (limitEnergyClassical A μ u).toReal =
      ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ := by
    rw [h_lim_split, ← ofReal_integral_eq_lintegral_ofReal hint_lim_ball
      (ae_of_all _ fun x ↦ limitYoungFuncVec_nonneg hA μ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun x _ ↦
        limitYoungFuncVec_nonneg hA μ _)]
  have h_tail_toReal :
      (∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ).toReal ≤
        K_tail * (1 - s) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_tail_int
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK_tail_nn h1s_pos.le)] at hle
  have h_lt_δ :
      |(∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ).toReal +
          (∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ).toReal -
          ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ| < δ := by
    have htri := abs_add_le
      ((∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ).toReal -
        ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ)
      ((∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ).toReal)
    rw [show (∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ).toReal -
          ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ +
          (∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ).toReal =
        (∫⁻ x in Metric.ball (0 : E) (2 * R), fracEnergyDensity A μ s u x ∂μ).toReal +
          (∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ, fracEnergyDensity A μ s u x ∂μ).toReal -
          ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ by ring,
      abs_of_nonneg ENNReal.toReal_nonneg] at htri
    have hB_lt : B_err s < δ := hB
    dsimp [B_err] at hB_lt
    linarith
  refine ⟨?_, h_fe_fin⟩
  rw [h_fe_split, ENNReal.toReal_add h_inner_fin.ne
    (h_tail_int.trans_lt ENNReal.ofReal_lt_top).ne, h_lim_toReal]
  exact h_lt_δ

end DensityBound

end Papers.arxiv_2502_07568
