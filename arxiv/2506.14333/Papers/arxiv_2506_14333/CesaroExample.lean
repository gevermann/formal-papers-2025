module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2506_14333.OneVarBoundedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Continuous Cesàro Operator and Unboundedness for `0 < p < 1`

Formalization of the continuous Cesàro operator `cesaroOp` on `(0, 1)`, its `L^p(0, 1)`
boundedness for `1 < p ≤ ∞`, and the concluding counterexample on `0 < p < 1` from A. R. Mirotin,
*Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue spaces*
(`arXiv:2506.14333v1`), including an `L^1 ∩ L^p` cutoff witness showing unboundedness of `cesaroOp`
in `L^p(0, 1)` for `0 < p < 1`.

## Main declarations

* `Papers.arxiv_2506_14333.cesaroOp`, `Papers.arxiv_2506_14333.cesaroMap`,
  `Papers.arxiv_2506_14333.cesaroDensity`: the continuous Cesàro integral operator
  `f ↦ (x ↦ ∫ u in Set.Ioo (0 : ℝ) 1, f (u * x))`, its mapping family on `(0, 1)`, and its
  weak-agreement density factor.
* `Papers.arxiv_2506_14333.cesaroOp_eq_hausdorffOneVarOp` and
  `Papers.arxiv_2506_14333.agreesWeaklyWith_cesaroMap`: identification of `cesaroOp` as a
  one-variable Hausdorff-type operator whose mapping family agrees weakly with Lebesgue measure
  restricted to `(0, 1)`.
* `Papers.arxiv_2506_14333.hausdorffOneVarNorm_cesaro_top`,
  `Papers.arxiv_2506_14333.hausdorffOneVarNorm_cesaro_of_ne_top`,
  `Papers.arxiv_2506_14333.hausdorffOneVarNorm_cesaro_lt_top`,
  `Papers.arxiv_2506_14333.cesaroOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_cesaroOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.coeFn_cesaroOpCLM`,
  `Papers.arxiv_2506_14333.norm_cesaroOpCLM_le`,
  `Papers.arxiv_2506_14333.norm_cesaroOpCLM_le_of_ne_top`,
  `Papers.arxiv_2506_14333.norm_cesaroOpCLM_top_le`, and
  `Papers.arxiv_2506_14333.cesaroOpCLM_ne_zero`: `L^p(0, 1)` boundedness of `cesaroOp` for
  `1 < p ≤ ∞`, explicit Hardy-type norm bounds `p / (p - 1)` (and `1` at `∞`), and nontriviality.
* `Papers.arxiv_2506_14333.cesaroTestPower`, `Papers.arxiv_2506_14333.memLp_cesaroTestPower`,
  `Papers.arxiv_2506_14333.not_integrableOn_cesaroTestPower`,
  `Papers.arxiv_2506_14333.cesaroOp_cesaroTestPower_lintegral_eq_top`,
  `Papers.arxiv_2506_14333.cesaro_unbounded_of_zero_lt_lt_one`,
  `Papers.arxiv_2506_14333.cesaroTestCutoff`, and
  `Papers.arxiv_2506_14333.cesaroOp_unbounded_l1_lp_of_zero_lt_lt_one`: counterexample family
  `x ↦ x ^ (-α)` (`1 < α < 1 / p`) showing `f_α ∈ L^p(0, 1) \ L¹(0, 1)` with pointwise divergence
  and its `L^1 ∩ L^p` truncation `g_n x = min (x ^ (-α)) n` showing `‖cesaroOp g_n‖_p → ∞` while
  `1 ≤ ‖g_n‖_p ≤ ‖f_α‖_p < ∞`.

## Source correspondence

* Section 2, Example 2.9 (Example 9 on `0 < p < 1`, `Bdd_Lq_Lp_arXiv.tex:329-336`): `cesaroOp`,
  `cesaroTestPower`, `memLp_cesaroTestPower`, `not_integrableOn_cesaroTestPower`,
  `cesaroOp_cesaroTestPower_lintegral_eq_top`, `cesaro_unbounded_of_zero_lt_lt_one`,
  `cesaroTestCutoff`, and `cesaroOp_unbounded_l1_lp_of_zero_lt_lt_one`.
* Section 2, Corollary 2.6 (Corollary 6, `Bdd_Lq_Lp_arXiv.tex:262-264`, applied to `cesaroOp` for
  `1 < p ≤ ∞`): `cesaroOp_eq_hausdorffOneVarOp`, `agreesWeaklyWith_cesaroMap`,
  `hausdorffOneVarNorm_cesaro_top`, `hausdorffOneVarNorm_cesaro_of_ne_top`,
  `hausdorffOneVarNorm_cesaro_lt_top`, `cesaroOpCLM`, `coeFn_cesaroOpCLM`,
  `norm_cesaroOpCLM_le`, `norm_cesaroOpCLM_le_of_ne_top`, and `norm_cesaroOpCLM_top_le`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal

section CesaroOperator

/-- The continuous Cesàro integral operator on `(0, 1)`, acting on `f : ℝ → ℂ` by
`x ↦ ∫ u in Set.Ioo (0 : ℝ) 1, f (u * x)`. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroOp (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, f (u * x)

/-- Function-level defining equation for `cesaroOp`. -/
theorem cesaroOp_def (f : ℝ → ℂ) :
    cesaroOp f = fun x ↦ ∫ u in Set.Ioo (0 : ℝ) 1, f (u * x) := by
  rfl

/-- Pointwise evaluation of `cesaroOp` as a Bochner integral over `(0, 1)`. -/
@[simp]
theorem cesaroOp_apply (f : ℝ → ℂ) (x : ℝ) :
    cesaroOp f x = ∫ u in Set.Ioo (0 : ℝ) 1, f (u * x) := by
  rfl

/-- Mapping family on `ℝ` acting as dilation `x ↦ u * x` for `u ∈ (0, 1)` and as the identity map
outside `(0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroMap (u x : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then u * x else x

/-- Function-level defining equation for `cesaroMap`. -/
theorem cesaroMap_def :
    cesaroMap = fun u x ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then u * x else x := by
  rfl

/-- Pointwise evaluation of `cesaroMap`. -/
@[simp, grind =]
theorem cesaroMap_apply (u x : ℝ) :
    cesaroMap u x = if u ∈ Set.Ioo (0 : ℝ) 1 then u * x else x := by
  rfl

/-- Evaluation of `cesaroMap` for `u ∈ (0, 1)`. -/
theorem cesaroMap_of_mem {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    cesaroMap u x = u * x := by
  simp [hu]

/-- Evaluation of `cesaroMap` for `u ∉ (0, 1)`. -/
theorem cesaroMap_of_notMem {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    cesaroMap u x = x := by
  simp [hu]

/-- Weak-agreement density function for `cesaroMap`, equal to `u` on `(0, 1)` and `1`
outside `(0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroDensity (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then u else 1

/-- Function-level defining equation for `cesaroDensity`. -/
theorem cesaroDensity_def :
    cesaroDensity = fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then u else 1 := by
  rfl

/-- Pointwise evaluation of `cesaroDensity`. -/
@[simp, grind =]
theorem cesaroDensity_apply (u : ℝ) :
    cesaroDensity u = if u ∈ Set.Ioo (0 : ℝ) 1 then u else 1 := by
  rfl

/-- Evaluation of `cesaroDensity` for `u ∈ (0, 1)`. -/
theorem cesaroDensity_of_mem {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cesaroDensity u = u := by
  simp [hu]

/-- Evaluation of `cesaroDensity` for `u ∉ (0, 1)`. -/
theorem cesaroDensity_of_notMem {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    cesaroDensity u = 1 := by
  simp [hu]

/-- Pointwise identification of `cesaroOp` as the one-variable Hausdorff-type operator with unit
kernel and mapping family `cesaroMap` over Lebesgue measure restricted to `(0, 1)`. -/
theorem cesaroOp_eq_hausdorffOneVarOp (f : ℝ → ℂ) (x : ℝ) :
    cesaroOp f x =
      hausdorffOneVarOp (fun _ ↦ (1 : ℂ)) cesaroMap (volume.restrict (Set.Ioo (0 : ℝ) 1)) f x := by
  rw [cesaroOp_apply, hausdorffOneVarOp_apply]
  refine (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_).symm
  simp [hu]

/-- Joint measurability of the Cesàro mapping family `cesaroMap`. -/
theorem measurable_cesaroMap : Measurable (Function.uncurry cesaroMap) := by
  have heq : Function.uncurry cesaroMap =
      fun z : ℝ × ℝ ↦ if z.1 ∈ Set.Ioo (0 : ℝ) 1 then z.1 * z.2 else z.2 := by
    ext z
    simp [Function.uncurry]
  rw [heq]
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
    (measurable_fst.mul measurable_snd) measurable_snd

/-- The Cesàro mapping family `cesaroMap` agrees weakly with Lebesgue measure restricted to
`(0, 1)` with density factor `cesaroDensity`. -/
theorem agreesWeaklyWith_cesaroMap :
    AgreesWeaklyWith cesaroMap (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      cesaroDensity := by
  refine (agreesWeaklyWith_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · have heq : cesaroDensity = fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then u else 1 := by
      ext u
      simp
    rw [heq]
    exact Measurable.ite measurableSet_Ioo measurable_id measurable_const
  · intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simpa [hu] using hu.1
    · simp [hu]
  · intro u E hE _
    refine ⟨hE.preimage (measurable_cesaroMap.comp measurable_prodMk_left), ?_⟩
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have hsub : cesaroMap u ⁻¹' E ∩ Set.Ioo (0 : ℝ) 1 ⊆
          (u * ·) ⁻¹' (E ∩ Set.Ioo (0 : ℝ) 1) := by
        intro x hx
        have hux_mem : u * x ∈ E := by simpa [hu] using hx.1
        have hux_pos : 0 < u * x := mul_pos hu.1 hx.2.1
        have hux_lt : u * x < 1 :=
          (mul_lt_mul_of_pos_right hu.2 hx.2.1).trans (by simpa using hx.2.2)
        exact ⟨hux_mem, hux_pos, hux_lt⟩
      rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo]
      calc
        volume (cesaroMap u ⁻¹' E ∩ Set.Ioo (0 : ℝ) 1)
            ≤ volume ((u * ·) ⁻¹' (E ∩ Set.Ioo (0 : ℝ) 1)) := measure_mono hsub
        _ = ENNReal.ofReal |u⁻¹| * volume (E ∩ Set.Ioo (0 : ℝ) 1) :=
            Real.volume_preimage_mul_left hu.1.ne' _
        _ = ENNReal.ofReal (cesaroDensity u)⁻¹ * volume (E ∩ Set.Ioo (0 : ℝ) 1) := by
            rw [cesaroDensity_of_mem hu, abs_of_pos (inv_pos.mpr hu.1)]
    · have hpre : cesaroMap u ⁻¹' E = E := by
        ext x
        simp [hu]
      rw [hpre, cesaroDensity_of_notMem hu, inv_one, ENNReal.ofReal_one, one_mul]

end CesaroOperator

section PositiveBoundedness

/-- For `p = ∞`, the weighted one-variable Cesàro norm on `(0, 1)` equals `1`. -/
theorem hausdorffOneVarNorm_cesaro_top :
    hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      cesaroDensity ∞ = 1 := by
  rw [hausdorffOneVarNorm_top, setLIntegral_const]
  simp [Real.volume_Ioo]

/-- For `1 < p < ∞`, the weighted one-variable Cesàro norm on `(0, 1)` equals
`ENNReal.ofReal (p.toReal / (p.toReal - 1))`. -/
theorem hausdorffOneVarNorm_cesaro_of_ne_top {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) :
    hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      cesaroDensity p = ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
  rw [hausdorffOneVarNorm_of_ne_top _ _ _ hptop]
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp
  have hexp : -1 < -(1 / p.toReal) := by
    have hlt : 1 / p.toReal < 1 := (div_lt_one (zero_lt_one.trans hp_real)).mpr hp_real
    linarith
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / p.toReal))) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hexp
  have hcongr :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ‖(1 : ℂ)‖ₑ * ENNReal.ofReal (cesaroDensity u ^ (-(1 / p.toReal))) ∂volume =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / p.toReal))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [eNorm_one, one_mul, cesaroDensity_of_mem hu]
  have hnn : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ u ^ (-(1 / p.toReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.rpow_nonneg hu.1.le _
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hexp)]
  have hne : -(1 / p.toReal) + 1 ≠ 0 := by linarith
  have hp_ne : p.toReal ≠ 0 := (zero_lt_one.trans hp_real).ne'
  have hadd : -(1 / p.toReal) + 1 = (p.toReal - 1) / p.toReal := by
    field_simp [hp_ne]
    ring
  rw [Real.one_rpow, Real.zero_rpow hne, sub_zero, hadd, one_div_div]

/-- Fineness of the weighted one-variable Cesàro norm on `(0, 1)` for every `1 < p ≤ ∞`. -/
theorem hausdorffOneVarNorm_cesaro_lt_top {p : ℝ≥0∞} (hp : 1 < p) :
    hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      cesaroDensity p < ⊤ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [hausdorffOneVarNorm_cesaro_top]
    exact ENNReal.one_lt_top
  · rw [hausdorffOneVarNorm_cesaro_of_ne_top hp hptop]
    exact ENNReal.ofReal_lt_top

/-- The continuous Cesàro operator on `L^p(0, 1)` for `1 < p ≤ ∞`, constructed as a bounded
`ℂ`-linear operator via the one-variable Hausdorff boundedness result. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    Lp ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  hausdorffOneVarOpCLM (measurable_const (a := (1 : ℂ))) measurable_cesaroMap
    agreesWeaklyWith_cesaroMap (hausdorffOneVarNorm_cesaro_lt_top hp)

/-- Almost-everywhere representative of `cesaroOpCLM` evaluated against any `(0, 1)`-a.e. equal
function `g : ℝ → ℂ`. -/
theorem coeFn_cesaroOpCLM_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {f : Lp ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1))} {g : ℝ → ℂ}
    (hfg : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    cesaroOpCLM hp f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] cesaroOp g := by
  refine (coeFn_hausdorffOneVarOpCLM_of_ae_eq (measurable_const (a := (1 : ℂ)))
    measurable_cesaroMap agreesWeaklyWith_cesaroMap
    (hausdorffOneVarNorm_cesaro_lt_top hp) hfg).trans (.of_forall fun x ↦ ?_)
  exact (cesaroOp_eq_hausdorffOneVarOp g x).symm

/-- Almost-everywhere representative of `cesaroOpCLM`. -/
theorem coeFn_cesaroOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : Lp ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cesaroOpCLM hp f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] cesaroOp f :=
  coeFn_cesaroOpCLM_of_ae_eq hp .rfl

/-- Operator norm bound for `cesaroOpCLM` in terms of `hausdorffOneVarNorm`. -/
theorem norm_cesaroOpCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖cesaroOpCLM hp‖ ≤
      (hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1))
        cesaroDensity p).toReal :=
  norm_hausdorffOneVarOpCLM_le (measurable_const (a := (1 : ℂ))) measurable_cesaroMap
    agreesWeaklyWith_cesaroMap (hausdorffOneVarNorm_cesaro_lt_top hp)

/-- Hardy-type operator norm bound `p / (p - 1)` for `cesaroOpCLM` when `1 < p < ∞`. -/
theorem norm_cesaroOpCLM_le_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ∞) :
    ‖cesaroOpCLM hp‖ ≤ p.toReal / (p.toReal - 1) := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp
  have hnonneg : 0 ≤ p.toReal / (p.toReal - 1) :=
    div_nonneg (zero_le_one.trans hp_real.le) (sub_nonneg.mpr hp_real.le)
  refine (norm_cesaroOpCLM_le hp).trans_eq ?_
  rw [hausdorffOneVarNorm_cesaro_of_ne_top hp hptop, ENNReal.toReal_ofReal hnonneg]

/-- Operator norm bound `1` for `cesaroOpCLM` at `p = ∞`. -/
theorem norm_cesaroOpCLM_top_le :
    ‖cesaroOpCLM (p := ∞) ENNReal.one_lt_top‖ ≤ 1 := by
  refine (norm_cesaroOpCLM_le ENNReal.one_lt_top).trans_eq ?_
  rw [hausdorffOneVarNorm_cesaro_top, ENNReal.toReal_one]

/-- For every `1 < p ≤ ∞`, the continuous Cesàro operator `cesaroOpCLM` on `L^p(0, 1)` is
nonzero. -/
theorem cesaroOpCLM_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    cesaroOpCLM hp ≠ 0 := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg_mem : MemLp g p (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_indicator_const p measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr (by
        rw [Measure.restrict_apply_self, Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top))
  let f : Lp ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hg_mem.toLp g
  have hfg := coeFn_cesaroOpCLM_of_ae_eq hp (f := f) hg_mem.coeFn_toLp
  intro hzero
  have hf_zero : cesaroOpCLM hp f = 0 := by simp [hzero]
  have hae0 : (cesaroOpCLM hp f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    rw [hf_zero]
    exact Lp.coeFn_zero ℂ p (volume.restrict (Set.Ioo (0 : ℝ) 1))
  have hae_eq : cesaroOp g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := hfg.symm.trans hae0
  have hpos : 0 < volume (Set.Ioo (0 : ℝ) 1) := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    exact zero_lt_one
  obtain ⟨x, hx_mem, hx_eq⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually
    ((ae_restrict_iff' measurableSet_Ioo).mp hae_eq)).exists
  have hval : cesaroOp g x = 1 := by
    rw [cesaroOp_apply]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, g (u * x) =
        ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hux : u * x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hu.1 hx_mem.1,
          (mul_lt_mul_of_pos_right hu.2 hx_mem.1).trans (by simpa using hx_mem.2)⟩
      simp [g, hux]
    rw [hcongr, setIntegral_const, Complex.real_smul, mul_one, measureReal_def, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, Complex.ofReal_one]
  rw [hval, Pi.zero_apply] at hx_eq
  exact one_ne_zero (hx_eq hx_mem)

end PositiveBoundedness

section Counterexample

/-- Power function `x ↦ (x ^ (-α) : ℝ)` viewed in `ℂ`, serving as a test function on `(0, 1)`
for `0 < p < 1` and `1 < α < 1 / p`. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroTestPower (α x : ℝ) : ℂ :=
  ((x ^ (-α) : ℝ) : ℂ)

/-- Function-level defining equation for `cesaroTestPower`. -/
theorem cesaroTestPower_def (α : ℝ) :
    cesaroTestPower α = fun x ↦ ((x ^ (-α) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `cesaroTestPower`. -/
@[simp, grind =]
theorem cesaroTestPower_apply (α x : ℝ) :
    cesaroTestPower α x = ((x ^ (-α) : ℝ) : ℂ) := by
  rfl

/-- For `0 < p` and `α < 1 / p`, the test power `cesaroTestPower α` belongs to `L^p(0, 1)`. -/
theorem memLp_cesaroTestPower {p α : ℝ} (hp0 : 0 < p) (hα : α < 1 / p) :
    MemLp (cesaroTestPower α) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hap : α * (ENNReal.ofReal p).toReal < 1 := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact (lt_div_iff₀ hp0).mp hα
  have hreal : MemLp (fun t : ℝ ↦ t ^ (-α)) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    TauCeti.memLp_rpow_neg_restrict_Ioo zero_lt_one ENNReal.ofReal_ne_top hap
  have heq : cesaroTestPower α = fun t ↦ ((t ^ (-α) : ℝ) : ℂ) := cesaroTestPower_def α
  rw [heq]
  exact hreal.mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hreal.aestronglyMeasurable)
    (.of_forall fun t ↦ by simp [Complex.norm_real])

/-- For `1 < α`, `cesaroTestPower α` is not Lebesgue integrable on `(0, 1)`. -/
theorem not_integrableOn_cesaroTestPower {α : ℝ} (hα : 1 < α) :
    ¬ IntegrableOn (cesaroTestPower α) (Set.Ioo (0 : ℝ) 1) volume := by
  intro hint
  have hnorm : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun hint.norm (fun x hx ↦ ?_) measurableSet_Ioo
    simp only [cesaroTestPower_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  have hlt : -1 < -α := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hnorm
  linarith

/-- For `1 < α` and every `x ∈ (0, 1)`, the Cesàro integrand `u ↦ cesaroTestPower α (u * x)`
has infinite `lintegral` norm and is not integrable on `(0, 1)`. -/
theorem cesaroOp_cesaroTestPower_lintegral_eq_top {α x : ℝ} (hα : 1 < α)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume = ⊤ ∧
      ¬ IntegrableOn (fun u ↦ cesaroTestPower α (u * x)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hmeas : Measurable (cesaroTestPower α) :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (-α))
  have h_not_hfi :
      ¬ HasFiniteIntegral (cesaroTestPower α) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro hhfi
    exact not_integrableOn_cesaroTestPower hα ⟨hmeas.aestronglyMeasurable, hhfi⟩
  have h_top :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α u‖ₑ ∂volume = ⊤ :=
    top_le_iff.mp (not_lt.mp h_not_hfi)
  have h_eq :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume =
        (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α u‖ₑ ∂volume) *
          ENNReal.ofReal (x ^ (-α)) := by
    calc
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume
          = ∫⁻ u in Set.Ioo (0 : ℝ) 1,
              ‖cesaroTestPower α u‖ₑ * ENNReal.ofReal (x ^ (-α)) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            simp only [cesaroTestPower_apply, ← ofReal_norm, Complex.norm_real]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _),
              Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
              Real.mul_rpow hu.1.le hx.1.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _)]
      _ = (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α u‖ₑ ∂volume) *
            ENNReal.ofReal (x ^ (-α)) :=
          lintegral_mul_const _ hmeas.eNorm
  have hc_ne : ENNReal.ofReal (x ^ (-α)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx.1 (-α))).ne'
  have h_lint : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume = ⊤ := by
    rw [h_eq, h_top, ENNReal.top_mul hc_ne]
  refine ⟨h_lint, fun hint ↦ ?_⟩
  have hhfi : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume < ⊤ :=
    hint.hasFiniteIntegral
  rw [h_lint] at hhfi
  exact lt_irrefl ⊤ hhfi

/-- For every `0 < p < 1`, there exists `1 < α < 1 / p` such that `cesaroTestPower α` lies in
`L^p(0, 1) \ L¹(0, 1)` and, for every `x ∈ (0, 1)`, the Cesàro integrand
`u ↦ cesaroTestPower α (u * x)` has infinite `lintegral` norm and is not integrable on `(0, 1)`. -/
theorem cesaro_unbounded_of_zero_lt_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ α : ℝ, (1 < α ∧ α < 1 / p) ∧
      MemLp (cesaroTestPower α) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      ¬ IntegrableOn (cesaroTestPower α) (Set.Ioo (0 : ℝ) 1) volume ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖cesaroTestPower α (u * x)‖ₑ ∂volume = ⊤ ∧
          ¬ IntegrableOn (fun u ↦ cesaroTestPower α (u * x)) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1_lt : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  refine ⟨(1 + 1 / p) / 2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · exact memLp_cesaroTestPower hp0 (by linarith)
  · exact not_integrableOn_cesaroTestPower (by linarith)
  · intro x hx
    exact cesaroOp_cesaroTestPower_lintegral_eq_top (by linarith) hx

/-- Truncated power function `x ↦ min (x ^ (-α)) n` viewed in `ℂ`, forming a uniformly
`L^p`-bounded sequence in `L^1(0, 1) ∩ L^p(0, 1)` for `0 < p < 1` and `1 < α < 1 / p`. -/
@[nolint defsWithUnderscore]
noncomputable def cesaroTestCutoff (α : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((min (x ^ (-α)) (n : ℝ) : ℝ) : ℂ)

/-- Function-level defining equation for `cesaroTestCutoff`. -/
theorem cesaroTestCutoff_def (α : ℝ) (n : ℕ) :
    cesaroTestCutoff α n = fun x ↦ ((min (x ^ (-α)) (n : ℝ) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `cesaroTestCutoff`. -/
@[simp, grind =]
theorem cesaroTestCutoff_apply (α : ℝ) (n : ℕ) (x : ℝ) :
    cesaroTestCutoff α n x = ((min (x ^ (-α)) (n : ℝ) : ℝ) : ℂ) := by
  rfl

private lemma measurable_cesaroTestCutoff (α : ℝ) (n : ℕ) : Measurable (cesaroTestCutoff α n) :=
  Complex.continuous_ofReal.measurable.comp ((measurable_id.pow_const (-α)).min measurable_const)

/-- For every `α : ℝ` and `n : ℕ`, `cesaroTestCutoff α n` is bounded by `n` and therefore belongs
to `L¹(0, 1)`. -/
theorem integrableOn_cesaroTestCutoff (α : ℝ) (n : ℕ) :
    IntegrableOn (cesaroTestCutoff α n) (Set.Ioo (0 : ℝ) 1) volume := by
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine (integrable_const (n : ℝ) (μ := ν)).mono'
    (measurable_cesaroTestCutoff α n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h0 : 0 ≤ min (x ^ (-α)) (n : ℝ) :=
    le_min (Real.rpow_nonneg hx.1.le _) (Nat.cast_nonneg n)
  rw [cesaroTestCutoff_apply, Complex.norm_real, Real.norm_of_nonneg h0]
  exact min_le_right _ _

/-- For `0 < p`, `α < 1 / p`, and every `n : ℕ`, `cesaroTestCutoff α n` belongs to `L^p(0, 1)`
with `L^p` seminorm bounded by that of `cesaroTestPower α`. -/
theorem memLp_cesaroTestCutoff_and_le {p α : ℝ} (hp0 : 0 < p) (hα : α < 1 / p) (n : ℕ) :
    MemLp (cesaroTestCutoff α n) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      eLpNorm (cesaroTestCutoff α n) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        eLpNorm (cesaroTestPower α) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmem := memLp_cesaroTestPower hp0 hα
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖cesaroTestCutoff α n x‖ ≤ ‖cesaroTestPower α x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h0 : 0 ≤ min (x ^ (-α)) (n : ℝ) :=
      le_min (Real.rpow_nonneg hx.1.le _) (Nat.cast_nonneg n)
    simp only [cesaroTestCutoff_apply, cesaroTestPower_apply, Complex.norm_real,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact min_le_left _ _
  exact ⟨hmem.mono (measurable_cesaroTestCutoff α n).aestronglyMeasurable hle_ae,
    eLpNorm_mono_ae (measurable_cesaroTestCutoff α n).aestronglyMeasurable hle_ae⟩

/-- For `0 < p`, `0 ≤ α`, and `1 ≤ n`, `cesaroTestCutoff α n` has `L^p(0, 1)` seminorm at least
`1`. -/
theorem one_le_eLpNorm_cesaroTestCutoff {p α : ℝ} (hp0 : 0 < p) (hα : 0 ≤ α) {n : ℕ}
    (hn : 1 ≤ n) :
    1 ≤ eLpNorm (cesaroTestCutoff α n) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_ne : ν ≠ 0 := by
    intro h
    have h1 : ν Set.univ = 1 := by simp [ν, Real.volume_Ioo]
    rw [h] at h1
    simp at h1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h1 : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) ν = 1 := by
    rw [eLpNorm_const (1 : ℂ) hp_ne hν_ne, eNorm_one, one_mul]
    simp [ν, Real.volume_Ioo]
  rw [← h1]
  refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxp : 1 ≤ x ^ (-α) := by
    rw [Real.rpow_neg hx.1.le]
    refine one_le_inv₀ (Real.rpow_pos_of_pos hx.1 α) |>.mpr ?_
    exact Real.rpow_le_one hx.1.le hx.2.le hα
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmin : (1 : ℝ) ≤ min (x ^ (-α)) (n : ℝ) := le_min hxp hn_real
  simpa only [norm_one, cesaroTestCutoff_apply, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hmin)] using hmin

/-- Strengthened `L^1 ∩ L^p` counterexample for `0 < p < 1`: there exists `1 < α < 1 / p` such
that the truncated functions `g_n = cesaroTestCutoff α n` satisfy `g_n ∈ L^1(0, 1) ∩ L^p(0, 1)`,
have uniformly bounded `L^p` norm `1 ≤ ‖g_n‖_p ≤ ‖f_α‖_p < ∞` (for `n ≥ 1`), and produce
convergent Cesàro integrals whose `L^p(0, 1)` seminorms diverge (`∀ C < ⊤, ∃ n ≥ 1,
C * ‖g_n‖_p < ‖cesaroOp g_n‖_p`). -/
theorem cesaroOp_unbounded_l1_lp_of_zero_lt_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ α : ℝ, (1 < α ∧ α < 1 / p) ∧
      (∀ n : ℕ, IntegrableOn (cesaroTestCutoff α n) (Set.Ioo (0 : ℝ) 1) volume ∧
        MemLp (cesaroTestCutoff α n) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
        eLpNorm (cesaroTestCutoff α n) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
          eLpNorm (cesaroTestPower α) (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∀ C : ℝ≥0∞, C < ⊤ → ∃ n : ℕ, 1 ≤ n ∧
        C * eLpNorm (cesaroTestCutoff α n) (ENNReal.ofReal p)
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) <
          eLpNorm (cesaroOp (cesaroTestCutoff α n)) (ENNReal.ofReal p)
            (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  have h1_lt : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  let α : ℝ := (1 + 1 / p) / 2
  have hα1 : 1 < α := by dsimp [α]; linarith
  have hαp : α < 1 / p := by dsimp [α]; linarith
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨α, ⟨hα1, hαp⟩, fun n ↦ ?_, fun C hC ↦ ?_⟩
  · exact ⟨integrableOn_cesaroTestCutoff α n, (memLp_cesaroTestCutoff_and_le hp0 hαp n).1,
      (memLp_cesaroTestCutoff_and_le hp0 hαp n).2⟩
  · have hmem_pow := memLp_cesaroTestPower hp0 hαp
    let p₀ : ℝ≥0∞ := ENNReal.ofReal p
    have hp₀_ne : p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hp₀_top : p₀ ≠ ∞ := ENNReal.ofReal_ne_top
    have hp₀_real : p₀.toReal = p := ENNReal.toReal_ofReal hp0.le
    let H : ℕ → ℝ → ℝ := fun n x ↦ ∫ u in Set.Ioo (0 : ℝ) 1, min ((u * x) ^ (-α)) (n : ℝ)
    have hH_meas : ∀ n : ℕ, Measurable (H n) := fun n ↦ by
      have hjoint : StronglyMeasurable
          (Function.uncurry fun x u : ℝ ↦ min ((u * x) ^ (-α)) (n : ℝ)) :=
        (((measurable_snd.mul measurable_fst).pow_const (-α)).min
          measurable_const).stronglyMeasurable
      exact (hjoint.integral_prod_right (ν := ν)).measurable
    have hces_eq : ∀ (n : ℕ) (x : ℝ), cesaroOp (cesaroTestCutoff α n) x = ((H n x : ℝ) : ℂ) := by
      intro n x
      rw [cesaroOp_apply]
      change ∫ u in Set.Ioo (0 : ℝ) 1, ((min ((u * x) ^ (-α)) (n : ℝ) : ℝ) : ℂ) = _
      exact integral_complex_ofReal
    have hces_meas : ∀ n : ℕ, Measurable (cesaroOp (cesaroTestCutoff α n)) := fun n ↦ by
      have heq : cesaroOp (cesaroTestCutoff α n) = fun x ↦ ((H n x : ℝ) : ℂ) :=
        funext (hces_eq n)
      rw [heq]
      exact Complex.continuous_ofReal.measurable.comp (hH_meas n)
    have hint_sec : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        IntegrableOn (fun u ↦ min ((u * x) ^ (-α)) (n : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
      intro n x hx
      refine (integrable_const (n : ℝ) (μ := ν)).mono'
        (((measurable_id.mul_const x).pow_const (-α)).min measurable_const).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h0 : 0 ≤ min ((u * x) ^ (-α)) (n : ℝ) :=
        le_min (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _) (Nat.cast_nonneg n)
      rw [Real.norm_of_nonneg h0]
      exact min_le_right _ _
    have hH_nn : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ H n x := fun n x hx ↦
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        le_min (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _) (Nat.cast_nonneg n)
    let G : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then ‖cesaroOp (cesaroTestCutoff α n) x‖ₑ ^ p else 0
    have hG_meas : ∀ n : ℕ, Measurable (G n) := fun n ↦
      Measurable.ite measurableSet_Ioo ((hces_meas n).eNorm.pow_const p) measurable_const
    have hG_mono : Monotone G := by
      intro m n hmn x
      dsimp only [G]
      split_ifs with hx
      · refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [hces_eq m x, hces_eq n x, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (hH_nn m hx), Real.norm_of_nonneg (hH_nn n hx)]
        exact ENNReal.ofReal_le_ofReal (setIntegral_mono_on (hint_sec m hx) (hint_sec n hx)
          measurableSet_Ioo fun u _ ↦ min_le_min le_rfl (by exact_mod_cast hmn))
      · exact le_rfl
    have hG_sup : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → ⨆ n : ℕ, G n x = ⊤ := by
      intro x hx
      have hsec_sup : ⨆ n : ℕ, ‖cesaroOp (cesaroTestCutoff α n) x‖ₑ = ⊤ := by
        have hterm : ∀ n : ℕ, ‖cesaroOp (cesaroTestCutoff α n) x‖ₑ =
            ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (min ((u * x) ^ (-α)) (n : ℝ)) ∂volume := by
          intro n
          rw [hces_eq n x, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hH_nn n hx)]
          refine ofReal_integral_eq_lintegral_ofReal (hint_sec n hx) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact le_min (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _) (Nat.cast_nonneg n)
        simp_rw [hterm]
        have hmeas_u : ∀ n : ℕ, Measurable
            (fun u ↦ ENNReal.ofReal (min ((u * x) ^ (-α)) (n : ℝ))) := fun n ↦
          ENNReal.measurable_ofReal.comp
            (((measurable_id.mul_const x).pow_const (-α)).min measurable_const)
        have hmono_u :
            Monotone (fun (n : ℕ) u ↦ ENNReal.ofReal (min ((u * x) ^ (-α)) (n : ℝ))) :=
          fun m n hmn u ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hmn))
        rw [← lintegral_iSup hmeas_u hmono_u]
        have hpt_sup : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            (⨆ n : ℕ, ENNReal.ofReal (min ((u * x) ^ (-α)) (n : ℝ))) =
              ‖cesaroTestPower α (u * x)‖ₑ := by
          intro u hu
          refine le_antisymm (iSup_le fun n ↦ ?_) ?_
          · rw [cesaroTestPower_apply, ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _)]
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
          · obtain ⟨N, hN⟩ := exists_nat_ge ((u * x) ^ (-α))
            refine le_iSup_of_le N ?_
            rw [min_eq_left hN, cesaroTestPower_apply, ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hu.1 hx.1).le _)]
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt_sup]
        exact (cesaroOp_cesaroTestPower_lintegral_eq_top hα1 hx).1
      rw [eq_top_iff]
      refine le_of_forall_lt fun M hM ↦ ?_
      have hMp_lt : M ^ (1 / p) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hM.ne
      rw [← hsec_sup] at hMp_lt
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hMp_lt
      refine lt_iSup_iff.mpr ⟨n, ?_⟩
      dsimp only [G]
      simp only [hx, ↓reduceIte]
      calc
        M = (M ^ (1 / p)) ^ p := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
        _ < ‖cesaroOp (cesaroTestCutoff α n) x‖ₑ ^ p := ENNReal.rpow_lt_rpow hn hp0
    have hG_int_sup : ⨆ n : ℕ, ∫⁻ x, G n x ∂ν = ⊤ := by
      rw [← lintegral_iSup hG_meas hG_mono]
      have hcongr : ∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ n : ℕ, G n x) ∂volume =
          ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (⊤ : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hG_sup hx
      rw [hcongr, setLIntegral_const]
      simp [Real.volume_Ioo]
    let B : ℝ≥0∞ := C * eLpNorm (cesaroTestPower α) p₀ ν
    have hB_lt : B < ⊤ := ENNReal.mul_lt_top hC hmem_pow.eLpNorm_lt_top
    have hBp_lt : B ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le hB_lt.ne
    rw [← hG_int_sup] at hBp_lt
    obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.mp hBp_lt
    let n : ℕ := max n₀ 1
    have hn_le : ∫⁻ x, G n₀ x ∂ν ≤ ∫⁻ x, G n x ∂ν := lintegral_mono (hG_mono (le_max_left n₀ 1))
    have hG_eq_eLp : ∫⁻ x, G n x ∂ν = (eLpNorm (cesaroOp (cesaroTestCutoff α n)) p₀ ν) ^ p := by
      have hae : G n =ᵐ[ν] fun x ↦ ‖cesaroOp (cesaroTestCutoff α n) x‖ₑ ^ p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [G, hx, ↓reduceIte]
      rw [lintegral_congr_ae hae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀_ne hp₀_top (hces_meas n).aestronglyMeasurable,
        hp₀_real, one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have hlt_pow : B ^ p < (eLpNorm (cesaroOp (cesaroTestCutoff α n)) p₀ ν) ^ p :=
      hn₀.trans_le (hn_le.trans_eq hG_eq_eLp)
    have hlt_norm : B < eLpNorm (cesaroOp (cesaroTestCutoff α n)) p₀ ν := by
      have h := ENNReal.rpow_lt_rpow hlt_pow (one_div_pos.mpr hp0)
      simpa only [one_div, ENNReal.rpow_rpow_inv hp0.ne'] using h
    refine ⟨n, le_max_right n₀ 1, ?_⟩
    calc
      C * eLpNorm (cesaroTestCutoff α n) p₀ ν
          ≤ C * eLpNorm (cesaroTestPower α) p₀ ν := by
            gcongr
            exact (memLp_cesaroTestCutoff_and_le hp0 hαp n).2
      _ < eLpNorm (cesaroOp (cesaroTestCutoff α n)) p₀ ν := hlt_norm

end Counterexample

end Papers.arxiv_2506_14333
