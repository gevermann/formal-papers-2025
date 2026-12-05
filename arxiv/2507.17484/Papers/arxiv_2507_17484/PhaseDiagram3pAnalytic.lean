module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.PhaseDiagram3p

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Three-Parameter Phase Diagram: Real-Analyticity and Second-Parameter Derivatives

This module completes the analyticity statement of Yin's three-parameter phase diagram theorem
(Theorem 2.1) and establishes the $\beta_2$-derivatives and asymptotic CLT
variance for the three-parameter exponential random graph model of `arXiv:2507.17484v1`, proved in
standard Lean axioms:

1. **Joint real-analyticity**: `analyticAt_uStar3p_uncurry` and
   `analyticAt_variationalFreeEnergy3p_uncurry` on `regSet3p p q` (`2 ≤ p`, `2 ≤ q`), which for
   `2 ≤ p < q ≤ 5 * p - 1` coincides with `replicaSymmetricDomain3p \ phaseSurface3p p q`.
2. **Directional $\beta_2$-derivatives and CLT variance**: `analyticAt_uStar3p_snd`,
   `analyticAt_variationalFreeEnergy3p_snd`, `deriv_uStar3p_snd`, `deriv_uStar3p_snd_pos`,
   `deriv_variationalFreeEnergy3p_snd`, `deriv_deriv_variationalFreeEnergy3p_snd`, and the
   repaired three-parameter asymptotic variance
   `cltVariance3p q β₁ β₂ β₃ = (1 / 2) * u*² * ∂_{β₂} u* > 0`.
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2507_17484

/-- Joint real-analyticity of `uStar3p p q` on `regSet3p p q` for `2 ≤ p` and `2 ≤ q`. -/
theorem analyticAt_uStar3p_uncurry {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2) (β₁, β₂, β₃) := by
  have hreg' := (regSet3p_iff_mem_and_lt (β₁, β₂, β₃)).1 hreg
  let u₀ := uStar3p p q β₁ β₂ β₃
  have hu₀ : u₀ ∈ Set.Ioo 0 1 := uStar3p_mem_Ioo p q β₁ β₂ β₃
  have h1u₀ : 0 < 1 - u₀ := sub_pos.2 hu₀.2
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun w ↦
    Real.log (w.2 / (1 - w.2)) -
      (2 * w.1.2 * (q : ℝ) * w.2 ^ (q - 1) + 2 * w.1.1 * (p : ℝ) * w.2 ^ (p - 1))
  have hΨ_eq : Ψ ((β₂, β₃), u₀) = 2 * β₁ := by
    dsimp [Ψ]
    linarith only [logit_uStar3p hp1 hq1 β₁ β₂ β₃]
  have hΨ_an : AnalyticAt ℝ Ψ ((β₂, β₃), u₀) := by
    have hlog_eq : Ψ =ᶠ[𝓝 ((β₂, β₃), u₀)]
        fun w : (ℝ × ℝ) × ℝ ↦ Real.log w.2 - Real.log (1 - w.2) -
          (2 * w.1.2 * (q : ℝ) * w.2 ^ (q - 1) + 2 * w.1.1 * (p : ℝ) * w.2 ^ (p - 1)) := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀⟩] with w hw
      dsimp [Ψ]
      rw [Real.log_div hw.2.1.ne' (sub_pos.2 hw.2.2).ne']
    refine AnalyticAt.congr ?_ hlog_eq.symm
    have hx1 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ w.1.1) ((β₂, β₃), u₀) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).analyticAt _
    have hx2 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ w.1.2) ((β₂, β₃), u₀) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).analyticAt _
    have hu : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ w.2) ((β₂, β₃), u₀) :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).analyticAt _
    have hlog1 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ Real.log w.2) ((β₂, β₃), u₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun w : (ℝ × ℝ) × ℝ ↦ w.2)
        (analyticAt_id.log hu₀.1) hu
    have hlog2 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ Real.log (1 - w.2)) ((β₂, β₃), u₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun w : (ℝ × ℝ) × ℝ ↦ 1 - w.2)
        (analyticAt_id.log h1u₀) (analyticAt_const.sub hu)
    have ht1 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.2 * (q : ℝ) * w.2 ^ (q - 1))
        ((β₂, β₃), u₀) :=
      ((analyticAt_const.mul hx2).mul analyticAt_const).mul (hu.pow (q - 1))
    have ht2 : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.1 * (p : ℝ) * w.2 ^ (p - 1))
        ((β₂, β₃), u₀) :=
      ((analyticAt_const.mul hx1).mul analyticAt_const).mul (hu.pow (p - 1))
    exact (hlog1.sub hlog2).sub (ht1.add ht2)
  let s : ℝ :=
    (1 - genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u₀) / (u₀ * (1 - u₀))
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-(2 * (p : ℝ) * u₀ ^ (p - 1))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * (q : ℝ) * u₀ ^ (q - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs_pos : 0 < s := div_pos (sub_pos.2 hreg'.2) (mul_pos hu₀.1 h1u₀)
  have hΨ_fd : HasFDerivAt Ψ (L.coprod (s • ContinuousLinearMap.id ℝ ℝ)) ((β₂, β₃), u₀) := by
    let pX : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
    let pU : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    let p1 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pX
    let p2 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pX
    have hf1 : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ ↦ Real.log (w.2 / (1 - w.2)))
        ((1 / (u₀ * (1 - u₀))) • pU) ((β₂, β₃), u₀) := by
      have h1 := (hasDerivAt_logit hu₀).hasFDerivAt.comp ((β₂, β₃), u₀) pU.hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul, one_div, pU]
      ring
    have hpow_q : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ ↦ w.2 ^ (q - 1))
        (((q - 1 : ℝ) * u₀ ^ (q - 2)) • pU) ((β₂, β₃), u₀) := by
      have hq_eq : q - 1 = (q - 2) + 1 := by omega
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) ((q - 1 : ℝ) * u₀ ^ (q - 2)) u₀ := by
        rw [hq_eq]
        have h := hasDerivAt_pow (q - 2 + 1) u₀
        have hcast : ((q - 2 + 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub hq]; push_cast; ring
        rwa [hcast, Nat.add_sub_cancel] at h
      have h1 := hd.hasFDerivAt.comp ((β₂, β₃), u₀) pU.hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
      simp [pU, mul_comm]
    have hpow_p : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ ↦ w.2 ^ (p - 1))
        (((p - 1 : ℝ) * u₀ ^ (p - 2)) • pU) ((β₂, β₃), u₀) := by
      have hp_eq : p - 1 = (p - 2) + 1 := by omega
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1 : ℝ) * u₀ ^ (p - 2)) u₀ := by
        rw [hp_eq]
        have h := hasDerivAt_pow (p - 2 + 1) u₀
        have hcast : ((p - 2 + 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub hp]; push_cast; ring
        rwa [hcast, Nat.add_sub_cancel] at h
      have h1 := hd.hasFDerivAt.comp ((β₂, β₃), u₀) pU.hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
      simp [pU, mul_comm]
    have ht1 : HasFDerivAt
        (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.2 * (q : ℝ) * w.2 ^ (q - 1))
        ((2 * (q : ℝ) * u₀ ^ (q - 1)) • p2 +
          (2 * β₃ * (q : ℝ) * ((q - 1 : ℝ) * u₀ ^ (q - 2))) • pU) ((β₂, β₃), u₀) := by
      have hrew : (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.2 * (q : ℝ) * w.2 ^ (q - 1)) =
          fun w ↦ (2 * (q : ℝ) * w.1.2) * w.2 ^ (q - 1) := by ext w; ring
      rw [hrew]
      have hmul := (p2.hasFDerivAt.const_mul (2 * (q : ℝ))).mul hpow_q
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, p2, pX, pU]
      ring
    have ht2 : HasFDerivAt
        (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.1 * (p : ℝ) * w.2 ^ (p - 1))
        ((2 * (p : ℝ) * u₀ ^ (p - 1)) • p1 +
          (2 * β₂ * (p : ℝ) * ((p - 1 : ℝ) * u₀ ^ (p - 2))) • pU) ((β₂, β₃), u₀) := by
      have hrew : (fun w : (ℝ × ℝ) × ℝ ↦ 2 * w.1.1 * (p : ℝ) * w.2 ^ (p - 1)) =
          fun w ↦ (2 * (p : ℝ) * w.1.1) * w.2 ^ (p - 1) := by ext w; ring
      rw [hrew]
      have hmul := (p1.hasFDerivAt.const_mul (2 * (p : ℝ))).mul hpow_p
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, p1, pX, pU]
      ring
    refine (hf1.sub (ht1.add ht2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨⟨d2, d3⟩, du⟩
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, smul_eq_mul,
      L, s, pX, pU, p1, p2]
    rw [genW_def, curvCoeff3p_def]
    have hu0_ne : u₀ ≠ 0 := hu₀.1.ne'
    have h1u0_ne : 1 - u₀ ≠ 0 := h1u₀.ne'
    field_simp
    ring
  let v : (ℝ × ℝ) → ℝ → ℝ := fun x c ↦ uStar3p p q (c / 2) x.1 x.2
  have hv_cont :
      ContinuousAt (fun w : (ℝ × ℝ) × ℝ ↦ v w.1 w.2) ((β₂, β₃), Ψ ((β₂, β₃), u₀)) := by
    rw [hΨ_eq]
    have hcont3 := (isOpen_regSet3p_and_continuousAt p q hp hq).2 (β₁, β₂, β₃) hreg
    let lin : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
    have hlin_pt : lin ((β₂, β₃), 2 * β₁) = (β₁, β₂, β₃) := by
      ext <;> simp [lin]
    have hcomp :
        ContinuousAt (fun w : (ℝ × ℝ) × ℝ ↦ uStar3p p q (lin w).1 (lin w).2.1 (lin w).2.2)
          ((β₂, β₃), 2 * β₁) :=
      ContinuousAt.comp (g := fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2)
        (f := fun w : (ℝ × ℝ) × ℝ ↦ lin w)
        (by rw [hlin_pt]; exact hcont3) lin.continuous.continuousAt
    refine hcomp.congr ?_
    filter_upwards with w
    simp [v, lin, div_eq_inv_mul]
  have hv_eq :
      ∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 ((β₂, β₃), Ψ ((β₂, β₃), u₀)), Ψ (w.1, v w.1 w.2) = w.2 :=
    Filter.Eventually.of_forall fun w ↦ by
      dsimp [Ψ, v]
      linarith only [logit_uStar3p hp1 hq1 (w.2 / 2) w.1.1 w.1.2]
  have han := analyticAt_section_of_shear hΨ_an hΨ_fd hs_pos.ne'
    (by rw [hΨ_eq]; dsimp [v]; ring_nf; rfl) hv_cont hv_eq
  rw [hΨ_eq] at han
  let lin2 : (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hlin2_pt : lin2 (β₁, β₂, β₃) = ((β₂, β₃), 2 * β₁) := by
    ext <;> simp [lin2]
  have hcomp2 :
      AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ v (lin2 z).1 (lin2 z).2) (β₁, β₂, β₃) :=
    AnalyticAt.comp (g := fun w : (ℝ × ℝ) × ℝ ↦ v w.1 w.2)
      (f := fun z : ℝ × ℝ × ℝ ↦ lin2 z)
      (by rw [hlin2_pt]; exact han) (lin2.analyticAt (β₁, β₂, β₃))
  refine hcomp2.congr ?_
  filter_upwards with z
  simp [v, lin2]

/-- Joint real-analyticity of `variationalFreeEnergy3p p q` on `regSet3p p q` (`2 ≤ p`, `2 ≤ q`). -/
theorem analyticAt_variationalFreeEnergy3p_uncurry {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {β₁ β₂ β₃ : ℝ} (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ variationalFreeEnergy3p p q z.1 z.2.1 z.2.2)
      (β₁, β₂, β₃) := by
  have hu_an : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2) (β₁, β₂, β₃) :=
    analyticAt_uStar3p_uncurry hp hq hreg
  have hu₀ := uStar3p_mem_Ioo p q β₁ β₂ β₃
  have hb1 : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.1) (β₁, β₂, β₃) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt _
  have hb2 : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (β₁, β₂, β₃) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  have hb3 : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (β₁, β₂, β₃) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  have hent_an : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ binaryNegEntropy (uStar3p p q z.1 z.2.1 z.2.2))
      (β₁, β₂, β₃) :=
    AnalyticAt.comp (𝕜 := ℝ) (g := binaryNegEntropy)
      (f := fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2)
      (analyticAt_binaryNegEntropy hu₀) hu_an
  have h_eq : (fun z : ℝ × ℝ × ℝ ↦ variationalFreeEnergy3p p q z.1 z.2.1 z.2.2) =
      fun z : ℝ × ℝ × ℝ ↦
        z.2.2 * (uStar3p p q z.1 z.2.1 z.2.2) ^ q +
          z.2.1 * (uStar3p p q z.1 z.2.1 z.2.2) ^ p +
          z.1 * uStar3p p q z.1 z.2.1 z.2.2 -
          (1 / 2) * binaryNegEntropy (uStar3p p q z.1 z.2.1 z.2.2) := by
    ext z; rw [← scalarObj3p_def, scalarObj3p_uStar3p p q z.1 z.2.1 z.2.2]
  rw [h_eq]
  exact (((hb3.mul (hu_an.pow q)).add (hb2.mul (hu_an.pow p))).add (hb1.mul hu_an)).sub
    (analyticAt_const.mul hent_an)

/-- Real-analyticity of `b ↦ uStar3p p q β₁ b β₃` at `β₂` on `regSet3p p q`. -/
theorem analyticAt_uStar3p_snd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    AnalyticAt ℝ (fun b ↦ uStar3p p q β₁ b β₃) β₂ :=
  AnalyticAt.comp (g := fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2)
    (f := fun b : ℝ ↦ (β₁, b, β₃))
    (analyticAt_uStar3p_uncurry hp hq hreg)
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))

/-- Real-analyticity of `b ↦ variationalFreeEnergy3p p q β₁ b β₃` at `β₂` on `regSet3p p q`. -/
theorem analyticAt_variationalFreeEnergy3p_snd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    AnalyticAt ℝ (fun b ↦ variationalFreeEnergy3p p q β₁ b β₃) β₂ :=
  AnalyticAt.comp (g := fun z : ℝ × ℝ × ℝ ↦ variationalFreeEnergy3p p q z.1 z.2.1 z.2.2)
    (f := fun b : ℝ ↦ (β₁, b, β₃))
    (analyticAt_variationalFreeEnergy3p_uncurry hp hq hreg)
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))

/-- Explicit formula for `∂_{β₂} uStar3p p q β₁ β₂ β₃` on `regSet3p p q`. -/
theorem deriv_uStar3p_snd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    deriv (fun b ↦ uStar3p p q β₁ b β₃) β₂ =
      2 * (p : ℝ) * (uStar3p p q β₁ β₂ β₃) ^ p * (1 - uStar3p p q β₁ β₂ β₃) /
        (1 - genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) (uStar3p p q β₁ β₂ β₃)) := by
  have hreg' := (regSet3p_iff_mem_and_lt (β₁, β₂, β₃)).1 hreg
  let u : ℝ → ℝ := fun b ↦ uStar3p p q β₁ b β₃
  have hu_diff : DifferentiableAt ℝ u β₂ := (analyticAt_uStar3p_snd hp hq hreg).differentiableAt
  have hu₀ := uStar3p_mem_Ioo p q β₁ β₂ β₃
  have h1u₀ : 0 < 1 - u β₂ := sub_pos.2 hu₀.2
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hlogit : HasDerivAt (fun b ↦ Real.log (u b / (1 - u b)))
      ((1 / (u β₂ * (1 - u β₂))) * deriv u β₂) β₂ := by
    have h1 := (hasDerivAt_logit hu₀).comp β₂ hu_diff.hasDerivAt
    have h2 : (fun b ↦ Real.log (u b / (1 - u b))) =
        ((fun t : ℝ ↦ Real.log (t / (1 - t))) ∘ u) := rfl
    rwa [h2]
  have hpow_q : HasDerivAt (fun b ↦ (u b) ^ (q - 1))
      (((q - 1 : ℝ) * (u β₂) ^ (q - 2)) * deriv u β₂) β₂ := by
    have hq_eq : q - 1 = (q - 2) + 1 := by omega
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) ((q - 1 : ℝ) * (u β₂) ^ (q - 2)) (u β₂) := by
      rw [hq_eq]
      have h := hasDerivAt_pow (q - 2 + 1) (u β₂)
      have hcast : ((q - 2 + 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub hq]; push_cast; ring
      rwa [hcast, Nat.add_sub_cancel] at h
    have h1 := hd.comp β₂ hu_diff.hasDerivAt
    have h2 : (fun b ↦ (u b) ^ (q - 1)) = ((fun t : ℝ ↦ t ^ (q - 1)) ∘ u) := rfl
    rwa [h2]
  have hpow_p : HasDerivAt (fun b ↦ (u b) ^ (p - 1))
      (((p - 1 : ℝ) * (u β₂) ^ (p - 2)) * deriv u β₂) β₂ := by
    have hp_eq : p - 1 = (p - 2) + 1 := by omega
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1 : ℝ) * (u β₂) ^ (p - 2)) (u β₂) := by
      rw [hp_eq]
      have h := hasDerivAt_pow (p - 2 + 1) (u β₂)
      have hcast : ((p - 2 + 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub hp]; push_cast; ring
      rwa [hcast, Nat.add_sub_cancel] at h
    have h1 := hd.comp β₂ hu_diff.hasDerivAt
    have h2 : (fun b ↦ (u b) ^ (p - 1)) = ((fun t : ℝ ↦ t ^ (p - 1)) ∘ u) := rfl
    rwa [h2]
  have hterm_q : HasDerivAt (fun b ↦ 2 * β₃ * (q : ℝ) * (u b) ^ (q - 1))
      (2 * β₃ * (q : ℝ) * (((q - 1 : ℝ) * (u β₂) ^ (q - 2)) * deriv u β₂)) β₂ :=
    hpow_q.const_mul (2 * β₃ * (q : ℝ))
  have hterm_p : HasDerivAt (fun b ↦ 2 * b * (p : ℝ) * (u b) ^ (p - 1))
      ((2 * (p : ℝ)) * (u β₂) ^ (p - 1) +
        (2 * β₂ * (p : ℝ)) * (((p - 1 : ℝ) * (u β₂) ^ (p - 2)) * deriv u β₂)) β₂ := by
    have hrew : (fun b ↦ 2 * b * (p : ℝ) * (u b) ^ (p - 1)) =
        (fun b ↦ 2 * (p : ℝ) * b) * (fun b ↦ (u b) ^ (p - 1)) := by
      ext b; simp only [Pi.mul_apply]; ring
    rw [hrew]
    convert ((hasDerivAt_id β₂).const_mul (2 * (p : ℝ))).mul hpow_p using 1
    · rfl
    · dsimp only [id]; ring
  have hd_lhs : HasDerivAt
      (fun b ↦ Real.log (u b / (1 - u b)) -
        (2 * β₃ * (q : ℝ) * (u b) ^ (q - 1) + 2 * b * (p : ℝ) * (u b) ^ (p - 1)))
      ((1 / (u β₂ * (1 - u β₂))) * deriv u β₂ -
        (2 * β₃ * (q : ℝ) * (((q - 1 : ℝ) * (u β₂) ^ (q - 2)) * deriv u β₂) +
          ((2 * (p : ℝ)) * (u β₂) ^ (p - 1) +
            (2 * β₂ * (p : ℝ)) * (((p - 1 : ℝ) * (u β₂) ^ (p - 2)) * deriv u β₂)))) β₂ :=
    hlogit.sub (hterm_q.add hterm_p)
  have hconst : (fun b ↦ Real.log (u b / (1 - u b)) -
        (2 * β₃ * (q : ℝ) * (u b) ^ (q - 1) + 2 * b * (p : ℝ) * (u b) ^ (p - 1))) =
      fun _ ↦ 2 * β₁ := by
    ext b; dsimp [u]; linarith only [logit_uStar3p hp1 hq1 β₁ b β₃]
  rw [hconst] at hd_lhs
  have hzero := hd_lhs.unique (hasDerivAt_const β₂ (2 * β₁))
  have hden_pos : 0 < 1 - genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) (u β₂) := sub_pos.2 hreg'.2
  have hu0_ne : u β₂ ≠ 0 := hu₀.1.ne'
  have h1u0_ne : 1 - u β₂ ≠ 0 := h1u₀.ne'
  have hpowp : (u β₂) ^ (p - 1) * u β₂ = (u β₂) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  have hlin : (1 - genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) (u β₂)) * deriv u β₂ =
      2 * (p : ℝ) * (u β₂) ^ p * (1 - u β₂) := by
    have hmul := congrArg (fun t ↦ u β₂ * (1 - u β₂) * t) hzero
    rw [genW_def, curvCoeff3p_def]
    field_simp at hmul
    have hring : (1 - u β₂ * (1 - u β₂) *
          (2 * (β₃ * (q : ℝ) * (q - 1) * (u β₂) ^ (q - 2) +
            β₂ * (p : ℝ) * (p - 1) * (u β₂) ^ (p - 2)))) * deriv u β₂ -
        2 * (p : ℝ) * ((u β₂) ^ (p - 1) * u β₂) * (1 - u β₂) =
        deriv u β₂ -
          (u β₂ * (1 - u β₂)) *
            (2 * β₃ * (q : ℝ) * ((q - 1) * (u β₂) ^ (q - 2) * deriv u β₂) +
              (2 * (p : ℝ) * (u β₂) ^ (p - 1) +
                2 * β₂ * (p : ℝ) * ((p - 1) * (u β₂) ^ (p - 2) * deriv u β₂))) := by ring
    rw [hpowp] at hring
    linarith
  rw [eq_div_iff hden_pos.ne']
  linarith

/-- Strict positivity of `∂_{β₂} uStar3p p q β₁ β₂ β₃` on `regSet3p p q`. -/
theorem deriv_uStar3p_snd_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    0 < deriv (fun b ↦ uStar3p p q β₁ b β₃) β₂ := by
  have hreg' := (regSet3p_iff_mem_and_lt (β₁, β₂, β₃)).1 hreg
  have hu₀ := uStar3p_mem_Ioo p q β₁ β₂ β₃
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  rw [deriv_uStar3p_snd hp hq hreg]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp_pos) (pow_pos hu₀.1 p))
    (sub_pos.2 hu₀.2)) (sub_pos.2 hreg'.2)

/-- First `β₂`-derivative of `variationalFreeEnergy3p p q`:
`∂_{β₂} f_{β₁,β₂,β₃} = (uStar3p p q β₁ β₂ β₃) ^ p`. -/
theorem deriv_variationalFreeEnergy3p_snd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    deriv (fun b ↦ variationalFreeEnergy3p p q β₁ b β₃) β₂ =
      (uStar3p p q β₁ β₂ β₃) ^ p := by
  let u : ℝ → ℝ := fun b ↦ uStar3p p q β₁ b β₃
  have hu_diff : DifferentiableAt ℝ u β₂ := (analyticAt_uStar3p_snd hp hq hreg).differentiableAt
  have hu₀ := uStar3p_mem_Ioo p q β₁ β₂ β₃
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hf_eq : (fun b ↦ variationalFreeEnergy3p p q β₁ b β₃) =
      fun b ↦ β₃ * (u b) ^ q + b * (u b) ^ p + β₁ * u b - (1 / 2) * binaryNegEntropy (u b) := by
    ext b; rw [← scalarObj3p_def, scalarObj3p_uStar3p p q β₁ b β₃]
  have hd_uq : HasDerivAt (fun b ↦ (u b) ^ q) ((q : ℝ) * (u β₂) ^ (q - 1) * deriv u β₂) β₂ := by
    have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ q) ((q : ℝ) * (u β₂) ^ (q - 1)) (u β₂) := by
      rw [← hq_eq]; simpa [hq_eq] using hasDerivAt_pow (q - 1 + 1) (u β₂)
    have h1 := hd.comp β₂ hu_diff.hasDerivAt
    have h2 : (fun b ↦ (u b) ^ q) = ((fun t : ℝ ↦ t ^ q) ∘ u) := rfl
    rwa [h2]
  have hd_up : HasDerivAt (fun b ↦ (u b) ^ p) ((p : ℝ) * (u β₂) ^ (p - 1) * deriv u β₂) β₂ := by
    have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) ((p : ℝ) * (u β₂) ^ (p - 1)) (u β₂) := by
      rw [← hp_eq]; simpa [hp_eq] using hasDerivAt_pow (p - 1 + 1) (u β₂)
    have h1 := hd.comp β₂ hu_diff.hasDerivAt
    have h2 : (fun b ↦ (u b) ^ p) = ((fun t : ℝ ↦ t ^ p) ∘ u) := rfl
    rwa [h2]
  have hd1 := hd_uq.const_mul β₃
  have hd2 := (hasDerivAt_id β₂).mul hd_up
  have hd3 := hu_diff.hasDerivAt.const_mul β₁
  have hd4 := ((hasDerivAt_binaryNegEntropy hu₀).comp β₂ hu_diff.hasDerivAt).const_mul (1 / 2)
  have hd_f : HasDerivAt
      (fun b ↦ β₃ * (u b) ^ q + b * (u b) ^ p + β₁ * u b - (1 / 2) * binaryNegEntropy (u b))
      ((β₃ * ((q : ℝ) * (u β₂) ^ (q - 1) * deriv u β₂) +
          (1 * (u β₂) ^ p + β₂ * ((p : ℝ) * (u β₂) ^ (p - 1) * deriv u β₂))) +
        β₁ * deriv u β₂ - (1 / 2) * (Real.log (u β₂ / (1 - u β₂)) * deriv u β₂)) β₂ :=
    ((hd1.add hd2).add hd3).sub hd4
  rw [hf_eq, hd_f.deriv]
  have hlog := logit_uStar3p hp1 hq1 β₁ β₂ β₃
  dsimp [u] at hlog ⊢
  linear_combination -((1 / 2 : ℝ) * deriv (fun b ↦ uStar3p p q β₁ b β₃) β₂) * hlog

/-- Second `β₂`-derivative of `variationalFreeEnergy3p p q` on `regSet3p p q`:
`∂_{β₂β₂} f_{β₁,β₂,β₃} = p * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) * ∂_{β₂} uStar3p p q β₁ β₂ β₃`. -/
theorem deriv_deriv_variationalFreeEnergy3p_snd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {β₁ β₂ β₃ : ℝ} (hreg : (β₁, β₂, β₃) ∈ regSet3p p q) :
    deriv (deriv (fun b ↦ variationalFreeEnergy3p p q β₁ b β₃)) β₂ =
      (p : ℝ) * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) *
        deriv (fun b ↦ uStar3p p q β₁ b β₃) β₂ := by
  have hev_reg : ∀ᶠ b in 𝓝 β₂, (β₁, b, β₃) ∈ regSet3p p q :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
      ((isOpen_regSet3p hp hq).mem_nhds hreg)
  have hev_d : deriv (fun b ↦ variationalFreeEnergy3p p q β₁ b β₃) =ᶠ[𝓝 β₂]
      fun b ↦ (uStar3p p q β₁ b β₃) ^ p :=
    hev_reg.mono fun b hb ↦ deriv_variationalFreeEnergy3p_snd hp hq hb
  have hu_diff : DifferentiableAt ℝ (fun b ↦ uStar3p p q β₁ b β₃) β₂ :=
    (analyticAt_uStar3p_snd hp hq hreg).differentiableAt
  have hp1 : 1 ≤ p := by omega
  have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ p)
      ((p : ℝ) * (uStar3p p q β₁ β₂ β₃) ^ (p - 1)) (uStar3p p q β₁ β₂ β₃) := by
    rw [← hp_eq]; simpa [hp_eq] using hasDerivAt_pow (p - 1 + 1) (uStar3p p q β₁ β₂ β₃)
  have h1 := hd.comp β₂ hu_diff.hasDerivAt
  have h2 : HasDerivAt (fun b ↦ (uStar3p p q β₁ b β₃) ^ p)
      ((p : ℝ) * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) * deriv (fun b ↦ uStar3p p q β₁ b β₃) β₂) β₂ := by
    have h3 : (fun b ↦ (uStar3p p q β₁ b β₃) ^ p) =
        ((fun t : ℝ ↦ t ^ p) ∘ fun b ↦ uStar3p p q β₁ b β₃) := rfl
    rwa [h3]
  rw [hev_d.deriv_eq, h2.deriv]

/-- Repaired three-parameter asymptotic triangle CLT variance
`v(β₁, β₂, β₃) = (1 / 2) * (uStar3p 3 q β₁ β₂ β₃) ^ 2 * ∂_{β₂} uStar3p 3 q β₁ β₂ β₃`. -/
def cltVariance3p (q : ℕ) (β₁ β₂ β₃ : ℝ) : ℝ :=
  (1 / 2) * (uStar3p 3 q β₁ β₂ β₃) ^ 2 * deriv (fun b ↦ uStar3p 3 q β₁ b β₃) β₂

/-- Definitional unfolding of `cltVariance3p`. -/
theorem cltVariance3p_def (q : ℕ) (β₁ β₂ β₃ : ℝ) :
    cltVariance3p q β₁ β₂ β₃ =
      (1 / 2) * (uStar3p 3 q β₁ β₂ β₃) ^ 2 * deriv (fun b ↦ uStar3p 3 q β₁ b β₃) β₂ := by
  rfl

/-- Strict positivity of `cltVariance3p q β₁ β₂ β₃` on `regSet3p 3 q`. -/
theorem cltVariance3p_pos {q : ℕ} (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p 3 q) :
    0 < cltVariance3p q β₁ β₂ β₃ := by
  rw [cltVariance3p_def]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (uStar3p_mem_Ioo 3 q β₁ β₂ β₃).1))
    (deriv_uStar3p_snd_pos (by omega) hq hreg)

/-- Exact relation `(1 / 6) * ∂_{β₂β₂} f_{β₁,β₂,β₃} = cltVariance3p q β₁ β₂ β₃` for `p = 3`. -/
theorem one_sixth_deriv_deriv_variationalFreeEnergy3p_snd {q : ℕ} (hq : 2 ≤ q) {β₁ β₂ β₃ : ℝ}
    (hreg : (β₁, β₂, β₃) ∈ regSet3p 3 q) :
    (1 / 6 : ℝ) * deriv (deriv (fun b ↦ variationalFreeEnergy3p 3 q β₁ b β₃)) β₂ =
      cltVariance3p q β₁ β₂ β₃ := by
  rw [deriv_deriv_variationalFreeEnergy3p_snd (by omega) hq hreg, cltVariance3p_def]
  norm_num; ring

end Papers.arxiv_2507_17484
end
