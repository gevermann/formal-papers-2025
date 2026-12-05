module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06623.WeakSolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Stationary 1D elliptic $H^2(0,1)$ regularity (Section 5)

This file formalizes the stationary one-dimensional elliptic $H^2(0,1)$ regularity estimate
(`(5.3)`, `\label{e38}`) used in the proof of `Theorem 5.1` (`\label{theoreme5}`) in Section 5 of
Kouma et al., *Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a
heat exchanger* (`arXiv:2505.06623`):

For any $u \in \mathcal{V}$ and $f \in \mathbb{H}_2$ satisfying
$$
  \mathcal{A}(u, \boldsymbol{\phi}) - \mathcal{K}(u, \boldsymbol{\phi})
  = \mathcal{L}(f, \boldsymbol{\phi})
  \qquad \forall\,\boldsymbol{\phi} \in \mathcal{V},
$$
testing against $\boldsymbol{\phi} = \mathbf{e}_\alpha \varphi$ with
$\varphi \in \mathcal{D}(0,1)$ shows that $E_\alpha u_\alpha' \in H^1(0,1)$. Since
$E_\alpha \in C^1([0,1])$ satisfies $E_\alpha(x) \ge E_{\min} > 0$, dividing by $E_\alpha$ gives
$u_\alpha' \in H^1(0,1)$ with the quantitative bound
$$
  \|\tilde{u}\|_{(H^2(0,1))^4}^2 \le C_{\mathrm{ell}} \bigl(\|f\|_{\mathbb{H}_2}^2 +
  \|u\|_{\mathcal{V}}^2\bigr).
$$

## Main declarations

* `Papers.«arxiv-2505.06623».elliptic_regularity_H2`: stationary $H^2(0,1)$ lift and estimate
  `(5.3)` (`\label{e38}`).

## Source correspondence

* Section 5 (`kouma_projet2.tex`, lines 719–735): elliptic $H^2(0,1)$ regularity estimate `(5.3)`
  (`\label{e38}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Distributions ContDiff Topology

namespace Papers.arxiv_2505_06623

private theorem memLp_bdd_mul {f g : ℝ → ℝ} {c : ℝ}
    (hg : MemLp g 2 mu01) (hf : AEStronglyMeasurable f mu01)
    (hb : ∀ᵐ x ∂mu01, |f x| ≤ c) : MemLp (fun x => f x * g x) 2 mu01 := by
  refine hg.of_le_mul (c := c) (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private def couplingSourceComponent (C : HeatExchangerCoeff) (u : RegionProd C) (α : Region) :
    ℝ → ℝ :=
  match α with
  | .f => fun x => C.exchange 0 x * embedV C u .s x
  | .s => fun x => C.exchange 1 x * embedV C u .f x + C.exchange 2 x * embedV C u .g x
  | .g => fun x => C.exchange 3 x * embedV C u .s x + C.exchange 4 x * embedV C u .p x
  | .p => fun x => C.exchange 5 x * embedV C u .g x

private theorem couplingSourceComponent_memLp (C : HeatExchangerCoeff) (u : RegionProd C)
    (α : Region) : MemLp (couplingSourceComponent C u α) 2 mu01 := by
  have hterm : ∀ (j : Fin 6) (β : Region),
      MemLp (fun x => C.exchange j x * embedV C u β x) 2 mu01 := fun j β =>
    memLp_bdd_mul (Lp.memLp (embedV C u β)) (exchange_aestronglyMeasurable C j)
      (exchange_ae_abs_le C j)
  cases α with
  | f => exact hterm 0 .s
  | s => exact (hterm 1 .f).add (hterm 2 .g)
  | g => exact (hterm 3 .s).add (hterm 4 .p)
  | p => exact hterm 5 .g

private theorem regionSpace_inner_eq (C : HeatExchangerCoeff) (α : Region)
    (u v : RegionSpace C α) :
    ⟪u, v⟫_ℝ = weightedInner C α u.val.1 v.val.1 :=
  RegionSpace.inner_def u v

private theorem testFunction_lineDeriv_one (φ : 𝓓(omega01, ℝ)) (x : ℝ) :
    lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
  simp

private theorem testFunction_gradient_eq_deriv (φ : 𝓓(omega01, ℝ)) (x : ℝ) :
    _root_.gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
  have h2 : ⟪_root_.gradient (φ : ℝ → ℝ) x, (1 : ℝ)⟫_ℝ = fderiv ℝ (φ : ℝ → ℝ) x 1 :=
    InnerProductSpace.toDual_symm_apply
  simpa [fderiv_apply_one_eq_deriv] using h2

private theorem weightedInner_eq (C : HeatExchangerCoeff) (α : Region) (u v : H1Space) :
    weightedInner C α u v =
      (∫ x in Ioo (0 : ℝ) 1,
        C.diff α x * (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x)) +
        ∫ x in Ioo (0 : ℝ) 1,
          C.regionWeight α x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) :=
  weightedInner_eq_add C α u v

private theorem opK_single_test (C : HeatExchangerCoeff) (u : RegionProd C) (α : Region)
    (v₁ : H1Space) (hv₁ : v₁ ∈ regionSubmodule α) :
    opK C u (singleV C α ⟨v₁, hv₁⟩) α =
      ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x * TauCeti.W1p.value v₁ x := by
  cases α <;>
    simp [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, couplingSourceComponent,
      singleV_apply_same, RegionSpace.toL2_apply]

private theorem couplingSourceComponent_norm_sq_le (C : HeatExchangerCoeff) (u : RegionProd C)
    (α : Region) :
    ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x ^ 2 ≤
      4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by
  have hex_nn : 0 ≤ C.exchangeMax := C.exchangeMax_pos.le
  have hterm : ∀ (j : Fin 6) (β : Region),
      ∫ x in Ioo (0 : ℝ) 1, (C.exchange j x * embedV C u β x) ^ 2 ≤
        C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by
    intro j β
    have hint1 : Integrable (fun x => (C.exchange j x * embedV C u β x) ^ 2) mu01 :=
      (memLp_bdd_mul (Lp.memLp (embedV C u β)) (exchange_aestronglyMeasurable C j)
        (exchange_ae_abs_le C j)).integrable_sq
    have hint2 : Integrable (fun x => C.exchangeMax ^ 2 * embedV C u β x ^ 2) mu01 :=
      (Lp.memLp (embedV C u β)).integrable_sq.const_mul _
    have hmono : ∫ x in Ioo (0 : ℝ) 1, (C.exchange j x * embedV C u β x) ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1, C.exchangeMax ^ 2 * embedV C u β x ^ 2 := by
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hpos : 0 ≤ C.exchange j x := (C.exchange_pos j x hx).le
      have hle : C.exchange j x ≤ C.exchangeMax := C.le_exchangeMax j hx
      have hsq : C.exchange j x ^ 2 ≤ C.exchangeMax ^ 2 :=
        pow_le_pow_left₀ hpos hle 2
      calc (C.exchange j x * embedV C u β x) ^ 2
          = C.exchange j x ^ 2 * embedV C u β x ^ 2 := by ring
        _ ≤ C.exchangeMax ^ 2 * embedV C u β x ^ 2 := by gcongr
    have hnorm_β : ∫ x in Ioo (0 : ℝ) 1, embedV C u β x ^ 2 = ‖embedV C u β‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards with x
      simp [sq]
    have hβ_le : ‖embedV C u β‖ ^ 2 ≤ (‖embedV C‖ * ‖u‖) ^ 2 := by
      have h1 : ‖embedV C u β‖ ≤ ‖embedV C u‖ := PiLp.norm_apply_le _ β
      have h2 : ‖embedV C u‖ ≤ ‖embedV C‖ * ‖u‖ := (embedV C).le_opNorm u
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    rw [integral_const_mul, hnorm_β] at hmono
    calc ∫ x in Ioo (0 : ℝ) 1, (C.exchange j x * embedV C u β x) ^ 2
        ≤ C.exchangeMax ^ 2 * ‖embedV C u β‖ ^ 2 := hmono
      _ ≤ C.exchangeMax ^ 2 * (‖embedV C‖ * ‖u‖) ^ 2 := by gcongr
      _ = C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by ring
  have hnonneg : 0 ≤ C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  have hsum2 : ∀ (j₁ j₂ : Fin 6) (β₁ β₂ : Region),
      ∫ x in Ioo (0 : ℝ) 1,
        (C.exchange j₁ x * embedV C u β₁ x + C.exchange j₂ x * embedV C u β₂ x) ^ 2 ≤
        4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by
    intro j₁ j₂ β₁ β₂
    have ha : Integrable (fun x => (C.exchange j₁ x * embedV C u β₁ x) ^ 2) mu01 :=
      (memLp_bdd_mul (Lp.memLp (embedV C u β₁)) (exchange_aestronglyMeasurable C j₁)
        (exchange_ae_abs_le C j₁)).integrable_sq
    have hb : Integrable (fun x => (C.exchange j₂ x * embedV C u β₂ x) ^ 2) mu01 :=
      (memLp_bdd_mul (Lp.memLp (embedV C u β₂)) (exchange_aestronglyMeasurable C j₂)
        (exchange_ae_abs_le C j₂)).integrable_sq
    have hab : Integrable (fun x =>
        (C.exchange j₁ x * embedV C u β₁ x + C.exchange j₂ x * embedV C u β₂ x) ^ 2) mu01 :=
      ((memLp_bdd_mul (Lp.memLp (embedV C u β₁)) (exchange_aestronglyMeasurable C j₁)
        (exchange_ae_abs_le C j₁)).add
        (memLp_bdd_mul (Lp.memLp (embedV C u β₂)) (exchange_aestronglyMeasurable C j₂)
        (exchange_ae_abs_le C j₂))).integrable_sq
    have hpt : ∫ x in Ioo (0 : ℝ) 1,
        (C.exchange j₁ x * embedV C u β₁ x + C.exchange j₂ x * embedV C u β₂ x) ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1,
          (2 * (C.exchange j₁ x * embedV C u β₁ x) ^ 2 +
            2 * (C.exchange j₂ x * embedV C u β₂ x) ^ 2) := by
      refine integral_mono_ae hab ((ha.const_mul 2).add (hb.const_mul 2)) ?_
      filter_upwards with x
      nlinarith [sq_nonneg (C.exchange j₁ x * embedV C u β₁ x - C.exchange j₂ x * embedV C u β₂ x)]
    rw [integral_add (ha.const_mul 2) (hb.const_mul 2), integral_const_mul,
      integral_const_mul] at hpt
    linarith [hterm j₁ β₁, hterm j₂ β₂]
  cases α with
  | f => dsimp [couplingSourceComponent]; linarith [hterm 0 .s]
  | s => exact hsum2 1 2 .f .g
  | g => exact hsum2 3 4 .s .p
  | p => dsimp [couplingSourceComponent]; linarith [hterm 5 .g]

private theorem diff_aestronglyMeasurable (C : HeatExchangerCoeff) (α : Region) :
    AEStronglyMeasurable (C.diff α) mu01 :=
  ((C.diff_continuousOn α).aestronglyMeasurable_of_isCompact
    isCompact_Icc measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

private theorem diff_ae_abs_le (C : HeatExchangerCoeff) (α : Region) :
    ∀ᵐ x ∂mu01, |C.diff α x| ≤ C.diffMax := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxc := Ioo_subset_Icc_self hx
  rw [abs_of_pos (C.diff_pos α x hxc)]
  exact C.le_diffMax α hxc

private theorem regionWeight_aestronglyMeasurable (C : HeatExchangerCoeff) (α : Region) :
    AEStronglyMeasurable (C.regionWeight α) mu01 :=
  (C.regionWeight_continuousOn α).aestronglyMeasurable measurableSet_Ioo

private theorem regionWeight_ae_abs_le (C : HeatExchangerCoeff) (α : Region) :
    ∀ᵐ x ∂mu01, |C.regionWeight α x| ≤ 2 * C.exchangeMax := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [abs_of_pos (C.regionWeight_pos α hx)]
  exact C.regionWeight_le_two_mul_exchangeMax α hx

private lemma sq_sub_le_two_mul_sq_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private theorem norm_iteratedGradient_one_sq_le (uα : H2SobolevSpace) (g2 : ℝ → ℝ)
    (hgrad_ae : (fun x => TauCeti.Wkp.iteratedGradient 1 uα x 1) =ᵐ[mu01] g2) :
    ‖TauCeti.Wkp.iteratedGradient 1 uα‖ ^ 2 ≤ ∫ x in Ioo (0 : ℝ) 1, g2 x ^ 2 := by
  let G := TauCeti.Wkp.iteratedGradient 1 uα
  let eval1 : TauCeti.IteratedGradient ℝ 1 →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let wG : L2Space := eval1.compLp G
  have hwG_ae : (wG : ℝ → ℝ) =ᵐ[mu01] fun x => G x 1 :=
    ContinuousLinearMap.coeFn_compLp _ _
  have hwG_norm : ‖G‖ = ‖wG‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable G) (Lp.aestronglyMeasurable wG) ?_
    filter_upwards [hwG_ae] with x hx
    rw [hx, Real.norm_eq_abs]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
      have hv : G x v = v • G x 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hv, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    · simpa [Real.norm_eq_abs] using (G x).le_opNorm (1 : ℝ)
  change ‖G‖ ^ 2 ≤ _
  rw [hwG_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact le_of_eq (integral_congr_ae (by
    filter_upwards [hwG_ae, hgrad_ae] with x hx1 hx2
    have hx2' : G x 1 = g2 x := hx2
    simp [hx1, hx2', sq]))

private def ellipticRhsFun (C : HeatExchangerCoeff) (u : RegionProd C) (f : H2Space)
    (α : Region) : ℝ → ℝ := fun x =>
  -(f α x - C.regionWeight α x * TauCeti.W1p.value (u α).val.1 x -
    convectionSpeed C α * TauCeti.W1p.gradient (u α).val.1 x +
    couplingSourceComponent C u α x)

private def ellipticSecondDerivFun (C : HeatExchangerCoeff) (u : RegionProd C) (f : H2Space)
    (α : Region) : ℝ → ℝ := fun x =>
  (C.diff α x)⁻¹ *
    (ellipticRhsFun C u f α x - deriv (C.diff α) x * TauCeti.W1p.gradient (u α).val.1 x)

private theorem elliptic_regularity_exists_uα (C : HeatExchangerCoeff)
    (hdiff : ∀ α : Region, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1)) (dmax : ℝ)
    (hdmax_le : ∀ α : Region, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv (C.diff α) x| ≤ dmax)
    (u : RegionProd C) (f : H2Space)
    (hsol : coupledOp C u = (embedV C).gelfandDual f)
    (α : Region) :
    ∃ uα : H2SobolevSpace,
      TauCeti.Wkp.lowerOrder 1 uα = (u α).val.1 ∧
      (fun x => TauCeti.Wkp.iteratedGradient 1 uα x 1) =ᵐ[mu01] ellipticSecondDerivFun C u f α := by
  let u₁ : H1Space := (u α).val.1
  let rhsFun : ℝ → ℝ := ellipticRhsFun C u f α
  have hrhs_memLp : MemLp rhsFun 2 mu01 := by
    have hf_lp : MemLp (f α) 2 mu01 := Lp.memLp (f α)
    have hv_lp : MemLp (fun x => C.regionWeight α x * TauCeti.W1p.value u₁ x) 2 mu01 :=
      memLp_bdd_mul (Lp.memLp (TauCeti.W1p.value u₁)) (regionWeight_aestronglyMeasurable C α)
        (regionWeight_ae_abs_le C α)
    have hg_lp : MemLp (fun x => convectionSpeed C α * TauCeti.W1p.gradient u₁ x) 2 mu01 :=
      (Lp.memLp _).const_smul (convectionSpeed C α)
    have hk_lp : MemLp (couplingSourceComponent C u α) 2 mu01 :=
      couplingSourceComponent_memLp C u α
    exact (((hf_lp.sub hv_lp).sub hg_lp).add hk_lp).neg
  let fluxFun : ℝ → ℝ := fun x => C.diff α x * TauCeti.W1p.gradient u₁ x
  have hflux_memLp : MemLp fluxFun 2 mu01 :=
    memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) (diff_aestronglyMeasurable C α)
      (diff_ae_abs_le C α)
  have hflux_weak : TauCeti.HasWeakLineDerivOn volume omega01 fluxFun rhsFun 1 := by
    have hflux_loc : LocallyIntegrableOn fluxFun (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.locallyIntegrableOn (hflux_memLp.integrable one_le_two)
    have hrhs_loc : LocallyIntegrableOn rhsFun (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.locallyIntegrableOn (hrhs_memLp.integrable one_le_two)
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hflux_loc, hrhs_loc, fun φ => ?_⟩
    let v₁ : H1Space := TauCeti.W1p.ofTestFunctionₗ volume omega01 2 φ
    have hv₁ : v₁ ∈ regionSubmodule α :=
      h10_le_regionSubmodule α (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    let v : RegionProd C := singleV C α ⟨v₁, hv₁⟩
    have heq := congrArg (fun L => L v) hsol
    rw [coupledOp_apply] at heq
    have hsum_α : ∑ β : Region, (opA C u v β - opK C u v β) =
        opA C u v α - opK C u v α := by
      refine Finset.sum_eq_single α ?_ (fun h => (h (Finset.mem_univ α)).elim)
      intro β _ hβα
      have hAβ : opA C u v β = 0 := by
        simp only [opA_apply, formAlpha_def, v, singleV_apply_ne C hβα, inner_zero_right,
          RegionSpace.val_zero, Submodule.coe_zero, zero_add]
        have hv0 : (TauCeti.W1p.value (0 : H1Space) : ℝ → ℝ) =ᵐ[mu01] 0 := by
          rw [← TauCeti.W1p.valueL_apply, map_zero]
          exact Lp.coeFn_zero ℝ 2 mu01
        rw [integral_congr_ae (hv0.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero]),
          integral_zero, mul_zero]
      have hKβ : opK C u v β = 0 := by
        have hz : (0 : L2Space) =ᵐ[mu01] 0 := Lp.coeFn_zero ℝ 2 mu01
        cases β <;>
          · simp only [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, v, embedV_apply,
              singleV_apply_ne C hβα, map_zero]
            rw [integral_congr_ae (hz.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero])]
            exact integral_zero _ _
      rw [hAβ, hKβ, sub_self]
    have hrhs_ip : (embedV C).gelfandDual f v = ⟪f α, TauCeti.W1p.value v₁⟫_ℝ := by
      rw [ContinuousLinearMap.gelfandDual_apply, PiLp.inner_apply, Finset.sum_eq_single α]
      · simp [v, embedV_apply, singleV_apply_same, RegionSpace.toL2_apply]
      · intro β _ hβα
        simp [v, embedV_apply, singleV_apply_ne C hβα]
      · intro h
        exact (h (Finset.mem_univ α)).elim
    rw [hsum_α, hrhs_ip, opK_single_test] at heq
    have hval_ae :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := omega01) (p := 2) φ
    have hgrad_ae : (TauCeti.W1p.gradient v₁ : ℝ → ℝ) =ᵐ[mu01]
        fun x => lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      have h1 : (TauCeti.W1p.gradient v₁ : ℝ → ℝ) =ᵐ[mu01] _root_.gradient (φ : ℝ → ℝ) := by
        dsimp [v₁]
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := omega01) 2 φ
      filter_upwards [h1] with x hx
      rw [hx, testFunction_gradient_eq_deriv, testFunction_lineDeriv_one]
    have hφ_supp : ∀ x ∉ Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
    have hφ'_supp : ∀ x ∉ Ioo (0 : ℝ) 1, lineDeriv ℝ (φ : ℝ → ℝ) x 1 = 0 := fun x hx =>
      TauCeti.lineDeriv_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)) 1
    have hL_full : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • fluxFun x =
        ∫ x in Ioo (0 : ℝ) 1, C.diff α x * (TauCeti.W1p.gradient u₁ x *
          TauCeti.W1p.gradient v₁ x) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo (0 : ℝ) 1) (fun x hx => by rw [hφ'_supp x hx, zero_smul])]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx, smul_eq_mul]
      dsimp [fluxFun]
      ring
    have hR_full : ∫ x, (φ : ℝ → ℝ) x • rhsFun x =
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value v₁ x * rhsFun x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo (0 : ℝ) 1) (fun x hx => by rw [hφ_supp x hx, zero_smul])]
      refine integral_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      rw [hx, smul_eq_mul]
    have hweighted : opA C u v α =
        (∫ x in Ioo (0 : ℝ) 1, C.diff α x * (TauCeti.W1p.gradient u₁ x *
          TauCeti.W1p.gradient v₁ x)) +
        (∫ x in Ioo (0 : ℝ) 1, C.regionWeight α x * (TauCeti.W1p.value u₁ x *
          TauCeti.W1p.value v₁ x)) +
        convectionSpeed C α * ∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.gradient u₁ x * TauCeti.W1p.value v₁ x := by
      rw [opA_apply, formAlpha_def, regionSpace_inner_eq, weightedInner_eq]
      have hv_eq : (v α).val.1 = v₁ := by
        simp only [v, singleV_apply_same]
      rw [hv_eq]
    have hf_ip : ⟪f α, TauCeti.W1p.value v₁⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value v₁ x * f α x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards with x
      simp [mul_comm]
    have hint_rhs : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value v₁ x * rhsFun x =
        -((∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value v₁ x * f α x) -
          (∫ x in Ioo (0 : ℝ) 1, C.regionWeight α x * (TauCeti.W1p.value u₁ x *
            TauCeti.W1p.value v₁ x)) -
          convectionSpeed C α * (∫ x in Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient u₁ x * TauCeti.W1p.value v₁ x) +
          (∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x *
            TauCeti.W1p.value v₁ x)) := by
      have i1 : Integrable (fun x => TauCeti.W1p.value v₁ x * f α x) mu01 :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      have i2 : Integrable (fun x => C.regionWeight α x * (TauCeti.W1p.value u₁ x *
          TauCeti.W1p.value v₁ x)) mu01 :=
        ((Lp.memLp _).integrable_mul (Lp.memLp _)).bdd_mul
          (regionWeight_aestronglyMeasurable C α)
          (by simpa [Real.norm_eq_abs] using regionWeight_ae_abs_le C α)
      have i3 : Integrable (fun x => convectionSpeed C α *
          (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.value v₁ x)) mu01 :=
        ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
      have i4 : Integrable (fun x => couplingSourceComponent C u α x *
          TauCeti.W1p.value v₁ x) mu01 :=
        (couplingSourceComponent_memLp C u α).integrable_mul (Lp.memLp _)
      have hrew : (fun x => TauCeti.W1p.value v₁ x * rhsFun x) =
          fun x => -((TauCeti.W1p.value v₁ x * f α x -
            C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value v₁ x)) -
            convectionSpeed C α * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.value v₁ x) +
            couplingSourceComponent C u α x * TauCeti.W1p.value v₁ x) := by
        funext x; dsimp [rhsFun, ellipticRhsFun]; ring
      rw [hrew, integral_neg]
      congr 1
      have h12 := integral_sub i1 i2
      have h123 := integral_sub (i1.sub i2) i3
      have h1234 := integral_add ((i1.sub i2).sub i3) i4
      simp only [Pi.sub_apply] at h12 h123 h1234
      exact h1234.trans (by rw [h123, h12, integral_const_mul])
    rw [hL_full, hR_full, hint_rhs]
    rw [hweighted, hf_ip] at heq
    linarith
  let g2 : ℝ → ℝ := fun x =>
    (C.diff α x)⁻¹ * (rhsFun x - deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x)
  have hinv_meas : AEStronglyMeasurable (fun x => (C.diff α x)⁻¹) mu01 :=
    (((C.diff_continuousOn α).inv₀
      (fun x hx => (C.diff_pos α x hx).ne')).aestronglyMeasurable_of_isCompact
      isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hinv_ae : ∀ᵐ x ∂mu01, |(C.diff α x)⁻¹| ≤ C.diffMin⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxc := Ioo_subset_Icc_self hx
    have hpos : 0 < C.diff α x := C.diff_pos α x hxc
    rw [abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ C.diffMin_pos (C.diffMin_le α hxc)
  have hderiv_meas : AEStronglyMeasurable (deriv (C.diff α)) mu01 := by
    have hm1 : AEStronglyMeasurable (fun x => fderivWithin ℝ (C.diff α) (Icc 0 1) x 1) mu01 :=
      (((hdiff α).continuousOn_fderivWithin
        (uniqueDiffOn_Icc zero_lt_one) le_rfl).clm_apply
        continuousOn_const).aestronglyMeasurable_of_isCompact
        isCompact_Icc measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    refine hm1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [fderivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), fderiv_eq_smul_deriv]
    simp
  have hderiv_ae : ∀ᵐ x ∂mu01, |deriv (C.diff α) x| ≤ dmax := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hdmax_le α x hx
  have hg2_memLp : MemLp g2 2 mu01 := by
    have hd_lp : MemLp (fun x => deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) 2 mu01 :=
      memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) hderiv_meas hderiv_ae
    exact memLp_bdd_mul (hrhs_memLp.sub hd_lp) hinv_meas hinv_ae
  obtain ⟨W, hW_cont, hW_ae⟩ :=
    hflux_weak.exists_continuousOn_ae_eq
      (hrhs_memLp.integrable one_le_two : IntegrableOn rhsFun (Ioo (0 : ℝ) 1) volume)
  have hgrad_weak : TauCeti.HasWeakLineDerivOn volume omega01 (TauCeti.W1p.gradient u₁) g2 1 := by
    have hgu_lp : MemLp (TauCeti.W1p.gradient u₁) 2 mu01 := Lp.memLp _
    have hgu_loc : LocallyIntegrableOn (TauCeti.W1p.gradient u₁) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.locallyIntegrableOn (hgu_lp.integrable one_le_two)
    have hg2_loc : LocallyIntegrableOn g2 (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.locallyIntegrableOn (hg2_memLp.integrable one_le_two)
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hgu_loc, hg2_loc, fun φ => ?_⟩
    have hφ_cd1 : ContDiff ℝ 1 (φ : ℝ → ℝ) :=
      φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    let ψ : ℝ → ℝ := fun x =>
      if x ∈ Ioo (0 : ℝ) 1 then (C.diff α x)⁻¹ * (φ : ℝ → ℝ) x else 0
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hcd_on : ContDiffOn ℝ 1 (fun y => (C.diff α y)⁻¹ * (φ : ℝ → ℝ) y) (Ioo 0 1) :=
          (((hdiff α).mono Ioo_subset_Icc_self).inv
            (fun y hy => (C.diff_pos α y (Ioo_subset_Icc_self hy)).ne')).mul
            hφ_cd1.contDiffOn
        have hcongr : ψ =ᶠ[𝓝 x] fun y => (C.diff α y)⁻¹ * (φ : ℝ → ℝ) y := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          simp only [ψ, hy, ↓reduceIte]
        exact (hcd_on.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq hcongr
      · have hx_supp : x ∉ tsupport (φ : ℝ → ℝ) := fun h => hx (φ.tsupport_subset h)
        have hnhds : (tsupport (φ : ℝ → ℝ))ᶜ ∈ 𝓝 x :=
          (isOpen_compl_iff.2 (isClosed_tsupport _)).mem_nhds hx_supp
        have hcongr : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hnhds] with y hy
          have hφ0 : (φ : ℝ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [ψ, hφ0]
        exact contDiffAt_const.congr_of_eventuallyEq hcongr
    have hibp := hflux_weak.integral_deriv_smul_eq_sub
      (hrhs_memLp.integrable one_le_two : IntegrableOn rhsFun (Ioo (0 : ℝ) 1) volume)
      hW_cont hW_ae zero_le_one hψ_cd
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    rw [hψ0, hψ1, zero_smul, zero_smul, sub_zero, zero_sub] at hibp
    have hderiv_ψ : ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv ψ x = (-deriv (C.diff α) x / (C.diff α x) ^ 2) * (φ : ℝ → ℝ) x +
          (C.diff α x)⁻¹ * deriv (φ : ℝ → ℝ) x := by
      intro x hx
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
      have heq_nhds : ψ =ᶠ[𝓝 x] fun y => (C.diff α y)⁻¹ * (φ : ℝ → ℝ) y := by
        filter_upwards [hnhds] with y hy
        simp only [ψ, hy, ↓reduceIte]
      have hdE_diff : DifferentiableAt ℝ (C.diff α) x := C.diff_differentiableAt α hx
      have hdE : HasDerivAt (C.diff α) (deriv (C.diff α) x) x := hdE_diff.hasDerivAt
      have hdinv : HasDerivAt (fun y => (C.diff α y)⁻¹)
          (-deriv (C.diff α) x / (C.diff α x) ^ 2) x :=
        HasDerivAt.inv hdE (C.diff_pos α x (Ioo_subset_Icc_self hx)).ne'
      have hdφ : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x :=
        (hφ_cd1.differentiable one_ne_zero x).hasDerivAt
      rw [heq_nhds.deriv_eq]
      exact (hdinv.mul hdφ).deriv
    have hibp_Ioo : ∫ x in Ioo (0 : ℝ) 1, deriv ψ x * W x =
        -∫ x in Ioo (0 : ℝ) 1, ψ x * rhsFun x := by
      have h1 : ∫ x in (0 : ℝ)..1, deriv ψ x * W x = ∫ x in Ioo (0 : ℝ) 1, deriv ψ x * W x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have h2 : ∫ x in (0 : ℝ)..1, ψ x * rhsFun x = ∫ x in Ioo (0 : ℝ) 1, ψ x * rhsFun x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      simpa only [smul_eq_mul, h1, h2] using hibp
    have hL_ae : ∫ x in Ioo (0 : ℝ) 1, deriv ψ x * W x =
        ∫ x in Ioo (0 : ℝ) 1,
          (deriv (φ : ℝ → ℝ) x * TauCeti.W1p.gradient u₁ x -
            (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ *
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x))) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hW_ae] with x hx hWx
      have hEne : C.diff α x ≠ 0 := (C.diff_pos α x (Ioo_subset_Icc_self hx)).ne'
      rw [← hWx, hderiv_ψ x hx]
      dsimp [fluxFun]
      field_simp
      ring
    have hR_ae : ∫ x in Ioo (0 : ℝ) 1, ψ x * rhsFun x =
        ∫ x in Ioo (0 : ℝ) 1,
          (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ * rhsFun x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp only [ψ, hx, ↓reduceIte]
      ring
    have hφ_supp : ∀ x ∉ Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
    have hφ'_supp : ∀ x ∉ Ioo (0 : ℝ) 1, lineDeriv ℝ (φ : ℝ → ℝ) x 1 = 0 := fun x hx =>
      TauCeti.lineDeriv_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)) 1
    have hL_full : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.W1p.gradient u₁ x =
        ∫ x in Ioo (0 : ℝ) 1, deriv (φ : ℝ → ℝ) x * TauCeti.W1p.gradient u₁ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo (0 : ℝ) 1) (fun x hx => by rw [hφ'_supp x hx, zero_smul])]
      simp only [smul_eq_mul, testFunction_lineDeriv_one]
    have hR_full : ∫ x, (φ : ℝ → ℝ) x • g2 x =
        ∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * g2 x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo (0 : ℝ) 1) (fun x hx => by rw [hφ_supp x hx, zero_smul])]
      simp only [smul_eq_mul]
    have hd_lp : MemLp (fun x => deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) 2 mu01 :=
      memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) hderiv_meas hderiv_ae
    have hb_lp : MemLp (fun x => (C.diff α x)⁻¹ *
        (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x)) 2 mu01 :=
      memLp_bdd_mul hd_lp hinv_meas hinv_ae
    have ha_lp : MemLp (fun x => (C.diff α x)⁻¹ * rhsFun x) 2 mu01 :=
      memLp_bdd_mul hrhs_memLp hinv_meas hinv_ae
    have hφ_lp : MemLp (φ : ℝ → ℝ) 2 mu01 := by
      have hm : AEStronglyMeasurable (φ : ℝ → ℝ) mu01 :=
        φ.contDiff.continuous.aestronglyMeasurable
      exact MemLp.of_bound hm (sSup ((fun x => |(φ : ℝ → ℝ) x|) '' Icc 0 1))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact le_csSup ((isCompact_Icc.image_of_continuousOn
              φ.contDiff.continuous.continuousOn.norm).bddAbove)
              ⟨x, Ioo_subset_Icc_self hx, by simp⟩)
    have hφ'_lp : MemLp (deriv (φ : ℝ → ℝ)) 2 mu01 := by
      have hc : Continuous (deriv (φ : ℝ → ℝ)) :=
        hφ_cd1.continuous_deriv le_rfl
      exact MemLp.of_bound hc.aestronglyMeasurable
        (sSup ((fun x => |deriv (φ : ℝ → ℝ) x|) '' Icc 0 1))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact le_csSup ((isCompact_Icc.image_of_continuousOn hc.continuousOn.norm).bddAbove)
              ⟨x, Ioo_subset_Icc_self hx, by simp⟩)
    have hsplit_L : ∫ x in Ioo (0 : ℝ) 1,
          (deriv (φ : ℝ → ℝ) x * TauCeti.W1p.gradient u₁ x -
            (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ *
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x))) =
        (∫ x in Ioo (0 : ℝ) 1, deriv (φ : ℝ → ℝ) x * TauCeti.W1p.gradient u₁ x) -
          ∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ *
            (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x)) :=
      integral_sub (hφ'_lp.integrable_mul (Lp.memLp _)) (hφ_lp.integrable_mul hb_lp)
    have hsplit_R : ∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * g2 x =
        (∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ * rhsFun x)) -
          ∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * ((C.diff α x)⁻¹ *
            (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x)) := by
      have hsub := integral_sub (hφ_lp.integrable_mul ha_lp) (hφ_lp.integrable_mul hb_lp)
      refine (integral_congr_ae ?_).trans hsub
      filter_upwards with x
      simp only [Pi.mul_apply, g2]
      ring
    rw [hL_ae, hR_ae, hsplit_L] at hibp_Ioo
    rw [hL_full, hR_full, hsplit_R]
    linarith
  obtain ⟨uα, huα_lo⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    u₁ (OrthonormalBasis.singleton Unit ℝ) fun () () => by
      refine ⟨hg2_memLp.toLp g2, ?_⟩
      rw [OrthonormalBasis.singleton_apply]
      have h1 : (fun x => ⟪TauCeti.W1p.gradient u₁ x, (1 : ℝ)⟫_ℝ) =
          TauCeti.W1p.gradient u₁ := by
        funext x
        simp
      rw [h1]
      exact hgrad_weak.congr_ae_deriv hg2_memLp.coeFn_toLp.symm
  have hgrad_ae : (fun x => TauCeti.Wkp.iteratedGradient 1 uα x 1) =ᵐ[mu01] g2 := by
    have hw := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder uα
    rw [huα_lo] at hw
    exact hw.ae_eq hgrad_weak
  exact ⟨uα, huα_lo, hgrad_ae⟩

private theorem elliptic_regularity_bound (C : HeatExchangerCoeff)
    (hdiff : ∀ α : Region, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1))
    (cmin vmax dmax C_rhs C_g2 : ℝ)
    (hcmin : 0 < cmin) (hcmin_le : cmin ≤ C.vNormMin)
    (hvmax_ge : max C.convFluid C.convGas ≤ vmax)
    (hdmax_le : ∀ α : Region, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv (C.diff α) x| ≤ dmax)
    (hC_rhs : C_rhs = 4 * (1 + (4 * C.exchangeMax ^ 2 * cmin⁻¹ + vmax ^ 2 * cmin⁻¹ +
      4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2)))
    (hC_g2 : C_g2 = 2 * C.diffMin⁻¹ ^ 2 * (C_rhs + dmax ^ 2 * cmin⁻¹))
    (u : RegionProd C) (f : H2Space) (α : Region) (uα : H2SobolevSpace)
    (huα_lo : TauCeti.Wkp.lowerOrder 1 uα = (u α).val.1)
    (hgrad_ae : (fun x => TauCeti.Wkp.iteratedGradient 1 uα x 1) =ᵐ[mu01]
      ellipticSecondDerivFun C u f α) :
    ‖uα‖ ^ 2 ≤ (cmin⁻¹ + C_g2) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
  let u₁ : H1Space := (u α).val.1
  let rhsFun : ℝ → ℝ := ellipticRhsFun C u f α
  let g2 : ℝ → ℝ := ellipticSecondDerivFun C u f α
  have hrhs_memLp : MemLp rhsFun 2 mu01 := by
    have hf_lp : MemLp (f α) 2 mu01 := Lp.memLp (f α)
    have hv_lp : MemLp (fun x => C.regionWeight α x * TauCeti.W1p.value u₁ x) 2 mu01 :=
      memLp_bdd_mul (Lp.memLp (TauCeti.W1p.value u₁)) (regionWeight_aestronglyMeasurable C α)
        (regionWeight_ae_abs_le C α)
    have hg_lp : MemLp (fun x => convectionSpeed C α * TauCeti.W1p.gradient u₁ x) 2 mu01 :=
      (Lp.memLp _).const_smul (convectionSpeed C α)
    have hk_lp : MemLp (couplingSourceComponent C u α) 2 mu01 :=
      couplingSourceComponent_memLp C u α
    exact (((hf_lp.sub hv_lp).sub hg_lp).add hk_lp).neg
  have hinv_meas : AEStronglyMeasurable (fun x => (C.diff α x)⁻¹) mu01 :=
    (((C.diff_continuousOn α).inv₀
      (fun x hx => (C.diff_pos α x hx).ne')).aestronglyMeasurable_of_isCompact
      isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hinv_ae : ∀ᵐ x ∂mu01, |(C.diff α x)⁻¹| ≤ C.diffMin⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxc := Ioo_subset_Icc_self hx
    have hpos : 0 < C.diff α x := C.diff_pos α x hxc
    rw [abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ C.diffMin_pos (C.diffMin_le α hxc)
  have hderiv_meas : AEStronglyMeasurable (deriv (C.diff α)) mu01 := by
    have hm1 : AEStronglyMeasurable (fun x => fderivWithin ℝ (C.diff α) (Icc 0 1) x 1) mu01 :=
      (((hdiff α).continuousOn_fderivWithin
        (uniqueDiffOn_Icc zero_lt_one) le_rfl).clm_apply
        continuousOn_const).aestronglyMeasurable_of_isCompact
        isCompact_Icc measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    refine hm1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [fderivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), fderiv_eq_smul_deriv]
    simp
  have hderiv_ae : ∀ᵐ x ∂mu01, |deriv (C.diff α) x| ≤ dmax := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hdmax_le α x hx
  have hg2_memLp : MemLp g2 2 mu01 := by
    have hd_lp : MemLp (fun x => deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) 2 mu01 :=
      memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) hderiv_meas hderiv_ae
    exact memLp_bdd_mul (hrhs_memLp.sub hd_lp) hinv_meas hinv_ae
  have hu1_sq : ‖u₁‖ ^ 2 ≤ cmin⁻¹ * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
    have hlow := (RegionSpace.lower_norm_sq (u α)).trans'
      (mul_le_mul_of_nonneg_right hcmin_le (sq_nonneg _))
    have h1 : cmin * ‖u₁‖ ^ 2 ≤ ‖u α‖ ^ 2 := by
      simpa [u₁] using hlow
    have h2 : ‖u α‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u α) 2
    rw [inv_mul_eq_div, le_div_iff₀ hcmin]
    calc ‖u₁‖ ^ 2 * cmin = cmin * ‖u₁‖ ^ 2 := mul_comm _ _
      _ ≤ ‖u α‖ ^ 2 := h1
      _ ≤ ‖u‖ ^ 2 := h2
      _ ≤ ‖f‖ ^ 2 + ‖u‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hl2_sq : ∀ w : L2Space, ∫ x in Ioo (0 : ℝ) 1, w x ^ 2 = ‖w‖ ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with x
    simp [sq]
  have hg1_sq : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₁ x ^ 2 ≤
      cmin⁻¹ * ‖u‖ ^ 2 := by
    have h1 : ‖TauCeti.W1p.gradient u₁‖ ^ 2 ≤ ‖u₁‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.value u₁‖]
    have hlow := (RegionSpace.lower_norm_sq (u α)).trans'
      (mul_le_mul_of_nonneg_right hcmin_le (sq_nonneg _))
    have h3 : cmin * ‖u₁‖ ^ 2 ≤ ‖u α‖ ^ 2 := by simpa [u₁] using hlow
    have h4 : ‖u α‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u α) 2
    rw [hl2_sq, inv_mul_eq_div, le_div_iff₀ hcmin]
    calc ‖TauCeti.W1p.gradient u₁‖ ^ 2 * cmin = cmin * ‖TauCeti.W1p.gradient u₁‖ ^ 2 :=
          mul_comm _ _
      _ ≤ cmin * ‖u₁‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hcmin.le
      _ ≤ ‖u α‖ ^ 2 := h3
      _ ≤ ‖u‖ ^ 2 := h4
  have hv1_sq : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value u₁ x ^ 2 ≤
      cmin⁻¹ * ‖u‖ ^ 2 := by
    have h1 : ‖TauCeti.W1p.value u₁‖ ^ 2 ≤ ‖u₁‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient u₁‖]
    have hlow := (RegionSpace.lower_norm_sq (u α)).trans'
      (mul_le_mul_of_nonneg_right hcmin_le (sq_nonneg _))
    have h3 : cmin * ‖u₁‖ ^ 2 ≤ ‖u α‖ ^ 2 := by simpa [u₁] using hlow
    have h4 : ‖u α‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u α) 2
    rw [hl2_sq, inv_mul_eq_div, le_div_iff₀ hcmin]
    calc ‖TauCeti.W1p.value u₁‖ ^ 2 * cmin = cmin * ‖TauCeti.W1p.value u₁‖ ^ 2 :=
          mul_comm _ _
      _ ≤ cmin * ‖u₁‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hcmin.le
      _ ≤ ‖u α‖ ^ 2 := h3
      _ ≤ ‖u‖ ^ 2 := h4
  have hrhs_sq : ∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2 ≤ C_rhs * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
    have hf_sq : ∫ x in Ioo (0 : ℝ) 1, f α x ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [hl2_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le f α) 2
    have hkw_sq : ∫ x in Ioo (0 : ℝ) 1,
        (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2 ≤
        4 * C.exchangeMax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by
      have i1 : Integrable (fun x => (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) mu01 :=
        (memLp_bdd_mul (Lp.memLp (TauCeti.W1p.value u₁)) (regionWeight_aestronglyMeasurable C α)
          (regionWeight_ae_abs_le C α)).integrable_sq
      have i2 : Integrable (fun x => (2 * C.exchangeMax) ^ 2 * TauCeti.W1p.value u₁ x ^ 2) mu01 :=
        (Lp.memLp _).integrable_sq.const_mul _
      have hmono : ∫ x in Ioo (0 : ℝ) 1,
          (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2 ≤
          ∫ x in Ioo (0 : ℝ) 1, (2 * C.exchangeMax) ^ 2 * TauCeti.W1p.value u₁ x ^ 2 := by
        refine integral_mono_ae i1 i2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos : 0 ≤ C.regionWeight α x := (C.regionWeight_pos α hx).le
        have hle := C.regionWeight_le_two_mul_exchangeMax α hx
        have hsq := pow_le_pow_left₀ hpos hle 2
        calc (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2
            = C.regionWeight α x ^ 2 * TauCeti.W1p.value u₁ x ^ 2 := by ring
          _ ≤ (2 * C.exchangeMax) ^ 2 * TauCeti.W1p.value u₁ x ^ 2 := by gcongr
      rw [integral_const_mul] at hmono
      have hex_nn : 0 ≤ (2 * C.exchangeMax) ^ 2 := sq_nonneg _
      calc ∫ x in Ioo (0 : ℝ) 1, (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2
          ≤ (2 * C.exchangeMax) ^ 2 * ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value u₁ x ^ 2 := hmono
        _ ≤ (2 * C.exchangeMax) ^ 2 * (cmin⁻¹ * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hv1_sq hex_nn
        _ = 4 * C.exchangeMax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by ring
    have hconv_sq : ∫ x in Ioo (0 : ℝ) 1,
        (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2 ≤
        vmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by
      have hcs : convectionSpeed C α ^ 2 ≤ vmax ^ 2 := by
        cases α with
        | f =>
          rw [convectionSpeed_f]
          exact pow_le_pow_left₀ C.convFluid_pos.le ((le_max_left _ _).trans hvmax_ge) 2
        | s => simp [convectionSpeed_s, sq_nonneg vmax]
        | g =>
          rw [convectionSpeed_g, neg_sq]
          exact pow_le_pow_left₀ C.convGas_pos.le ((le_max_right _ _).trans hvmax_ge) 2
        | p => simp [convectionSpeed_p, sq_nonneg vmax]
      have heq : (fun x => (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) =
          fun x => convectionSpeed C α ^ 2 * TauCeti.W1p.gradient u₁ x ^ 2 := by
        funext x; ring
      rw [heq, integral_const_mul]
      calc convectionSpeed C α ^ 2 * ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₁ x ^ 2
          ≤ vmax ^ 2 * (cmin⁻¹ * ‖u‖ ^ 2) := by
            exact mul_le_mul hcs hg1_sq
              (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg vmax)
        _ = vmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by ring
    have hk_sq := couplingSourceComponent_norm_sq_le C u α
    have i_f : Integrable (fun x => f α x ^ 2) mu01 := (Lp.memLp _).integrable_sq
    have i_kw : Integrable (fun x => (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) mu01 :=
      (memLp_bdd_mul (Lp.memLp (TauCeti.W1p.value u₁)) (regionWeight_aestronglyMeasurable C α)
        (regionWeight_ae_abs_le C α)).integrable_sq
    have i_c : Integrable (fun x => (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) mu01 :=
      ((Lp.memLp _).const_smul (convectionSpeed C α)).integrable_sq
    have i_k : Integrable (fun x => couplingSourceComponent C u α x ^ 2) mu01 :=
      (couplingSourceComponent_memLp C u α).integrable_sq
    have hpt : ∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2 ≤
        4 * ((∫ x in Ioo (0 : ℝ) 1, f α x ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) +
          ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x ^ 2) := by
      have h12_int := integral_add i_f i_kw
      have h123_int := integral_add (i_f.add i_kw) i_c
      have h1234_int := integral_add ((i_f.add i_kw).add i_c) i_k
      simp only [Pi.add_apply] at h12_int h123_int h1234_int
      have hsum_int :
          ∫ x in Ioo (0 : ℝ) 1,
            4 * (((f α x ^ 2 + (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) +
              (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) +
              couplingSourceComponent C u α x ^ 2) =
          4 * ((∫ x in Ioo (0 : ℝ) 1, f α x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) +
            ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x ^ 2) := by
        rw [integral_const_mul]
        exact congrArg (4 * ·) (h1234_int.trans (by rw [h123_int, h12_int]))
      rw [← hsum_int]
      refine integral_mono_ae hrhs_memLp.integrable_sq
        (((i_f.add i_kw).add i_c).add i_k |>.const_mul 4) ?_
      filter_upwards with x
      dsimp [rhsFun, ellipticRhsFun]
      have h12 := sq_sub_le_two_mul_sq_add_sq (f α x)
        (C.regionWeight α x * TauCeti.W1p.value u₁ x)
      have h34 := sq_sub_le_two_mul_sq_add_sq (couplingSourceComponent C u α x)
        (convectionSpeed C α * TauCeti.W1p.gradient u₁ x)
      have htot := sq_sub_le_two_mul_sq_add_sq
        (f α x - C.regionWeight α x * TauCeti.W1p.value u₁ x)
        (convectionSpeed C α * TauCeti.W1p.gradient u₁ x - couplingSourceComponent C u α x)
      have hrew : (-(f α x - C.regionWeight α x * TauCeti.W1p.value u₁ x -
            convectionSpeed C α * TauCeti.W1p.gradient u₁ x +
            couplingSourceComponent C u α x)) ^ 2 =
          ((f α x - C.regionWeight α x * TauCeti.W1p.value u₁ x) -
            (convectionSpeed C α * TauCeti.W1p.gradient u₁ x -
              couplingSourceComponent C u α x)) ^ 2 := by ring
      have hrew34 : (convectionSpeed C α * TauCeti.W1p.gradient u₁ x -
            couplingSourceComponent C u α x) ^ 2 =
          (couplingSourceComponent C u α x -
            convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2 := by ring
      linarith
    rw [hC_rhs]
    have hsum_le :
        (((∫ x in Ioo (0 : ℝ) 1, f α x ^ 2) +
          ∫ x in Ioo (0 : ℝ) 1, (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) +
        ∫ x in Ioo (0 : ℝ) 1, (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) +
        ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x ^ 2 ≤
        ‖f‖ ^ 2 + 4 * C.exchangeMax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 +
          vmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 + 4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2 := by
      linarith
    calc ∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2
        ≤ 4 * ((((∫ x in Ioo (0 : ℝ) 1, f α x ^ 2) +
            ∫ x in Ioo (0 : ℝ) 1, (C.regionWeight α x * TauCeti.W1p.value u₁ x) ^ 2) +
          ∫ x in Ioo (0 : ℝ) 1, (convectionSpeed C α * TauCeti.W1p.gradient u₁ x) ^ 2) +
          ∫ x in Ioo (0 : ℝ) 1, couplingSourceComponent C u α x ^ 2) := hpt
      _ ≤ 4 * (‖f‖ ^ 2 + 4 * C.exchangeMax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 +
            vmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 + 4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ 4 * (1 + (4 * C.exchangeMax ^ 2 * cmin⁻¹ + vmax ^ 2 * cmin⁻¹ +
            4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2)) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
          have h1 : 0 ≤ 4 * C.exchangeMax ^ 2 * cmin⁻¹ := by positivity
          have h2 : 0 ≤ vmax ^ 2 * cmin⁻¹ := by positivity
          have h3 : 0 ≤ 4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2 := by positivity
          nlinarith only [h1, h2, h3, sq_nonneg ‖f‖, sq_nonneg ‖u‖]
  have hg2_sq : ∫ x in Ioo (0 : ℝ) 1, g2 x ^ 2 ≤ C_g2 * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
    have hd_sq : ∫ x in Ioo (0 : ℝ) 1,
        (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2 ≤
        dmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by
      have i1 : Integrable (fun x => (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) mu01 :=
        (memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) hderiv_meas
          hderiv_ae).integrable_sq
      have i2 : Integrable (fun x => dmax ^ 2 * TauCeti.W1p.gradient u₁ x ^ 2) mu01 :=
        (Lp.memLp _).integrable_sq.const_mul _
      have hmono : ∫ x in Ioo (0 : ℝ) 1,
          (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2 ≤
          ∫ x in Ioo (0 : ℝ) 1, dmax ^ 2 * TauCeti.W1p.gradient u₁ x ^ 2 := by
        refine integral_mono_ae i1 i2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hle := hdmax_le α x hx
        have hsq : deriv (C.diff α) x ^ 2 ≤ dmax ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        calc (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2
            = deriv (C.diff α) x ^ 2 * TauCeti.W1p.gradient u₁ x ^ 2 := by ring
          _ ≤ dmax ^ 2 * TauCeti.W1p.gradient u₁ x ^ 2 := by gcongr
      rw [integral_const_mul] at hmono
      calc ∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2
          ≤ dmax ^ 2 * ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₁ x ^ 2 := hmono
        _ ≤ dmax ^ 2 * (cmin⁻¹ * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hg1_sq (sq_nonneg dmax)
        _ = dmax ^ 2 * cmin⁻¹ * ‖u‖ ^ 2 := by ring
    have i1 : Integrable (fun x => rhsFun x ^ 2) mu01 := hrhs_memLp.integrable_sq
    have i2 : Integrable (fun x => (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) mu01 :=
      (memLp_bdd_mul (Lp.memLp (TauCeti.W1p.gradient u₁)) hderiv_meas
        hderiv_ae).integrable_sq
    have i_rhs : Integrable (fun x =>
        2 * C.diffMin⁻¹ ^ 2 * (rhsFun x ^ 2 +
          (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2)) mu01 :=
      (i1.add i2).const_mul _
    have hmono : ∫ x in Ioo (0 : ℝ) 1, g2 x ^ 2 ≤
        2 * C.diffMin⁻¹ ^ 2 *
          ((∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2) +
            ∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) := by
      have h12_int :
          ∫ x in Ioo (0 : ℝ) 1,
            (rhsFun x ^ 2 + (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) =
          (∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2) +
            ∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2 :=
        integral_add i1 i2
      have hmul_int :
          ∫ x in Ioo (0 : ℝ) 1,
            2 * C.diffMin⁻¹ ^ 2 * (rhsFun x ^ 2 +
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) =
          2 * C.diffMin⁻¹ ^ 2 *
            ∫ x in Ioo (0 : ℝ) 1,
              (rhsFun x ^ 2 + (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) :=
        integral_const_mul (r := (2 * C.diffMin⁻¹ ^ 2 : ℝ))
          (fun x => rhsFun x ^ 2 + (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2)
      have h_eq_rhs :
          ∫ x in Ioo (0 : ℝ) 1,
            2 * C.diffMin⁻¹ ^ 2 * (rhsFun x ^ 2 +
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) =
          2 * C.diffMin⁻¹ ^ 2 *
            ((∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2) +
              ∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) :=
        hmul_int.trans (congrArg (2 * C.diffMin⁻¹ ^ 2 * ·) h12_int)
      rw [← h_eq_rhs]
      refine integral_mono_ae hg2_memLp.integrable_sq i_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxc := Ioo_subset_Icc_self hx
      have hpos : 0 < C.diff α x := C.diff_pos α x hxc
      have hinv_le : (C.diff α x)⁻¹ ≤ C.diffMin⁻¹ :=
        inv_anti₀ C.diffMin_pos (C.diffMin_le α hxc)
      have hinv_sq : (C.diff α x)⁻¹ ^ 2 ≤ C.diffMin⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hinv_le 2
      have hsq2 := sq_sub_le_two_mul_sq_add_sq (rhsFun x)
        (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x)
      calc g2 x ^ 2 = (C.diff α x)⁻¹ ^ 2 *
            (rhsFun x - deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2 := by
            dsimp [g2, ellipticSecondDerivFun]; ring
        _ ≤ C.diffMin⁻¹ ^ 2 * (2 * (rhsFun x ^ 2 +
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2)) :=
            mul_le_mul hinv_sq hsq2 (sq_nonneg _) (sq_nonneg _)
        _ = 2 * C.diffMin⁻¹ ^ 2 * (rhsFun x ^ 2 +
              (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) := by ring
    rw [hC_g2]
    have hsum2 : (∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) ≤
        (C_rhs + dmax ^ 2 * cmin⁻¹) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
      have hdm : 0 ≤ dmax ^ 2 * cmin⁻¹ * ‖f‖ ^ 2 := by positivity
      linarith
    calc ∫ x in Ioo (0 : ℝ) 1, g2 x ^ 2
        ≤ 2 * C.diffMin⁻¹ ^ 2 *
            ((∫ x in Ioo (0 : ℝ) 1, rhsFun x ^ 2) +
              ∫ x in Ioo (0 : ℝ) 1, (deriv (C.diff α) x * TauCeti.W1p.gradient u₁ x) ^ 2) :=
            hmono
      _ ≤ 2 * C.diffMin⁻¹ ^ 2 * ((C_rhs + dmax ^ 2 * cmin⁻¹) * (‖f‖ ^ 2 + ‖u‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 2 * C.diffMin⁻¹ ^ 2 * (C_rhs + dmax ^ 2 * cmin⁻¹) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by ring
  have hiter_sq : ‖TauCeti.Wkp.iteratedGradient 1 uα‖ ^ 2 ≤ C_g2 * (‖f‖ ^ 2 + ‖u‖ ^ 2) :=
    (norm_iteratedGradient_one_sq_le uα g2 hgrad_ae).trans hg2_sq
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 uα, huα_lo]
  calc ‖u₁‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 1 uα‖ ^ 2
      ≤ cmin⁻¹ * (‖f‖ ^ 2 + ‖u‖ ^ 2) + C_g2 * (‖f‖ ^ 2 + ‖u‖ ^ 2) :=
        add_le_add hu1_sq hiter_sq
    _ = (cmin⁻¹ + C_g2) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by ring

/-- **Stationary 1D elliptic $H^2(0,1)$ regularity (`(5.3)`, `\label{e38}`)**:
When $E_\alpha \in C^1([0,1])$ for every $\alpha \in \mathcal{I}$, there exists a constant
$C_{\mathrm{ell}} > 0$ depending only on `C` such that whenever $u \in \mathcal{V}$ and
$f \in \mathbb{H}_2$ satisfy
$\mathcal{A}(u, \boldsymbol{\phi}) - \mathcal{K}(u, \boldsymbol{\phi}) =
\mathcal{L}(f, \boldsymbol{\phi})$ for all $\boldsymbol{\phi} \in \mathcal{V}$, each
component $u_\alpha$ is the $H^1(0,1)$ part of an element $\tilde{u}_\alpha \in H^2(0,1)$ with
$\|\tilde{u}\|_{(H^2(0,1))^4}^2 \le C_{\mathrm{ell}} \bigl(\|f\|_{\mathbb{H}_2}^2 +
\|u\|_{\mathcal{V}}^2\bigr)$. -/
theorem elliptic_regularity_H2 (C : HeatExchangerCoeff)
    (hdiff : ∀ α : Region, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1)) :
    ∃ C_ell : ℝ, 0 < C_ell ∧ ∀ (u : RegionProd C) (f : H2Space),
      coupledOp C u = (embedV C).gelfandDual f →
      ∃ uH2 : H2SobolevVec,
        (∀ α : Region, TauCeti.Wkp.lowerOrder 1 (uH2 α) = (u α).val.1) ∧
        ‖uH2‖ ^ 2 ≤ C_ell * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
  let cmin := C.vNormMin
  have hcmin : 0 < cmin := C.vNormMin_pos
  let vmax := max C.convFluid C.convGas
  have hvmax : 0 ≤ vmax := le_trans C.convFluid_pos.le (le_max_left _ _)
  let diffDeriv1 : Region → ℝ → ℝ := fun α x =>
    fderivWithin ℝ (C.diff α) (Icc 0 1) x 1
  have hderiv1_cont : ∀ α : Region, ContinuousOn (diffDeriv1 α) (Icc 0 1) := by
    intro α
    have hfd : ContinuousOn (fderivWithin ℝ (C.diff α) (Icc 0 1)) (Icc 0 1) :=
      (hdiff α).continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    exact hfd.clm_apply continuousOn_const
  have hderiv_eq_Ioo : ∀ (α : Region) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
      deriv (C.diff α) x = diffDeriv1 α x := by
    intro α x hx
    dsimp [diffDeriv1]
    rw [fderivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), fderiv_eq_smul_deriv]
    simp
  let dmaxEach : Region → ℝ := fun α =>
    sSup ((fun x => |diffDeriv1 α x|) '' Icc 0 1)
  have hdmax_bound : ∀ α : Region, ∀ x ∈ Icc (0 : ℝ) 1, |diffDeriv1 α x| ≤ dmaxEach α := by
    intro α x hx
    exact le_csSup ((isCompact_Icc.image_of_continuousOn (hderiv1_cont α).norm).bddAbove)
      ⟨x, hx, by simp⟩
  let dmax : ℝ := max (max (dmaxEach .f) (dmaxEach .s)) (max (dmaxEach .g) (dmaxEach .p))
  have hdmax_nn : 0 ≤ dmax := by
    have h0 : 0 ≤ |diffDeriv1 .f 0| := abs_nonneg _
    exact h0.trans ((hdmax_bound .f 0 (left_mem_Icc.2 zero_le_one)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hdmax_le : ∀ α : Region, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv (C.diff α) x| ≤ dmax := by
    intro α x hx
    rw [hderiv_eq_Ioo α hx]
    have h := hdmax_bound α x (Ioo_subset_Icc_self hx)
    cases α with
    | f => exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    | s => exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    | g => exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    | p => exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  let C_rhs : ℝ := 4 * (1 + (4 * C.exchangeMax ^ 2 * cmin⁻¹ + vmax ^ 2 * cmin⁻¹ +
    4 * C.exchangeMax ^ 2 * ‖embedV C‖ ^ 2))
  let C_g2 : ℝ := 2 * C.diffMin⁻¹ ^ 2 * (C_rhs + dmax ^ 2 * cmin⁻¹)
  let C_ell : ℝ := 4 * (cmin⁻¹ + C_g2)
  refine ⟨C_ell, by positivity, fun u f hsol => ?_⟩
  have hcomp : ∀ α : Region, ∃ uα : H2SobolevSpace,
      TauCeti.Wkp.lowerOrder 1 uα = (u α).val.1 ∧
      ‖uα‖ ^ 2 ≤ (cmin⁻¹ + C_g2) * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
    intro α
    obtain ⟨uα, huα_lo, hgrad_ae⟩ :=
      elliptic_regularity_exists_uα C hdiff dmax hdmax_le u f hsol α
    exact ⟨uα, huα_lo, elliptic_regularity_bound C hdiff cmin vmax dmax C_rhs C_g2 hcmin le_rfl
      le_rfl hdmax_le rfl rfl u f α uα huα_lo hgrad_ae⟩
  choose uH2_fn huH2_lo huH2_norm using hcomp
  let uH2 : H2SobolevVec := WithLp.toLp 2 uH2_fn
  refine ⟨uH2, huH2_lo, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ α : Region, ‖uH2 α‖ ^ 2
      ≤ ∑ _ : Region, (cmin⁻¹ + C_g2) * (‖f‖ ^ 2 + ‖u‖ ^ 2) :=
        Finset.sum_le_sum fun α _ => huH2_norm α
    _ = C_ell * (‖f‖ ^ 2 + ‖u‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Region.card_eq, nsmul_eq_mul,
          Nat.cast_ofNat, C_ell]
        ring

end Papers.arxiv_2505_06623
