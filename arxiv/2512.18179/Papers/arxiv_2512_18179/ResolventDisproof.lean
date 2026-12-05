module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18179.SemigroupSetup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Resolvent Equivalence and Case-1 Disproofs of Proposition 1 (`eq:22`, `eq:31`, `p1`)

Forward variational equivalence of the closed-loop resolvent (`eq:28`–`eq:34`, using `e^{-τ}` in
`resolventLambda3` rather than the print typo `e^{-r}` in `eq:31`), together with explicit Case-1
disproofs showing that in the weakly degenerate regime `(WD)` with positive axial force `q > 0`,
Lax–Milgram solutions of `(I - 𝔸) U = F` generally belong to `Q_{σ,q,0}(0, 1)` rather than
`Q_{σ,0}(0, 1)` (`prop1_literal_qsigma_disproof`, `prop1_literal_surjectivity_disproof`),
proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:28`–`eq:34` (lines 436–520): `resolventBilin_eq_resolventRHS_of_id_sub_eq`.
* `eq:22`–`eq:23` & Proposition 1 (`\label{p1}`, lines 357–369, 391, 620–639):
  `InLiteralBeamOperatorDomain`, `literalBeamOperatorImage`, `prop1_literal_qsigma_disproof`,
  `prop1_literal_surjectivity_disproof_at`, and `prop1_literal_surjectivity_disproof`.

## Formalization Notes

* Under `(WD)` with `q > 0` (`σ(x) = 4 x^{1/2}`, `q(x) = 1`), there exist explicit forcing terms
  `F ∈ ℋ` for every admissible control-gain tuple whose unique variational resolvent solution
  `u ∈ H_{σ,0}^2(0, 1)` lies in `Q_{σ,q,0}(0, 1)` (`σ u'' ∈ H^1`, `(σ u'')' - q u' ∈ H^1`),
  yet fails `σ u'' ∈ H^2(0, 1)` (`u ∉ Q_{σ,0}(0, 1)`). Thus `I - 𝔸_lit` fails to be surjective
  onto `ℋ` on the literal domain `D_lit(𝔸)` of `eq:22`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoRD : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01RD :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Forward Resolvent Variational Equivalence (`eq:28`–`eq:34`) -/

section ForwardResolvent

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ
local notation "𝒟" => beamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ

/-- Forward variational equivalence (`eq:28`–`eq:34`): any solution `U ∈ D(𝔸)` of
`(I - 𝔸) U = F` satisfies `𝔹₁(U.u, φ) = 𝕃₁(F; φ)` for all `φ ∈ H_{σ,0}^2(0, 1)`. -/
theorem resolventBilin_eq_resolventRHS_of_id_sub_eq
    (U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain)
    {F : ℋ}
    (hUF : (U : ℋ) - beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U = F)
    (φ : BeamH2Zero hσ) :
    resolventBilin q hq κ_r κ_v κ_b κ_a κ_d τ (U : ℋ).u φ =
      resolventRHS κ_v κ_a κ_d F φ := by
  let hU := (mem_beamOperator_domain_iff (U : ℋ)).mp U.2
  let hu := hU.inQSigmaQZero
  let v₀ := hU.velocityH2
  let w₀ := hU.delayH1
  have hu_sub : (U : ℋ).u - v₀ = F.u := by
    have hcomp := congrArg BeamEnergySpace.u hUF
    rw [BeamEnergySpace.u_sub, beamOperator_apply_u] at hcomp
    exact hcomp
  have hv_sub : (U : ℋ).v + TauCeti.W1p.gradient hu.flux = F.v := by
    have hcomp := congrArg BeamEnergySpace.v hUF
    rw [BeamEnergySpace.v_sub, beamOperator_apply_v, sub_neg_eq_add] at hcomp
    exact hcomp
  have hw_sub : TauCeti.W1p.value w₀ + τ⁻¹ • TauCeti.W1p.gradient w₀ = F.w := by
    have hcomp := congrArg BeamEnergySpace.w hUF
    rw [BeamEnergySpace.w_sub, beamOperator_apply_w, neg_smul, sub_neg_eq_add,
      ← hU.value_delayH1] at hcomp
    exact hcomp
  have hw_sol : w₀ = transportResolvent hτ v₀.evalOneL F.w :=
    eq_transportResolvent_of_ode hτ hw_sub hU.delay_trace_zero
  have hibp := hu.integral_gradient_flux_mul_valueL φ
  have hgrad_flux : TauCeti.W1p.gradient hu.flux = F.v - v₀.valueL := by
    rw [← hU.value_velocityH2] at hv_sub
    exact eq_sub_of_add_eq' hv_sub
  have hv_val : v₀.valueL = (U : ℋ).u.valueL - F.u.valueL := by
    rw [← hu_sub, map_sub]; abel
  have hgrad_int :
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.flux x * φ.valueL x =
        (∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * φ.valueL x) -
          ∫ x in Ioo (0 : ℝ) 1, (U : ℋ).u.valueL x * φ.valueL x := by
    have hi1 : IntegrableOn (fun x ↦ (F.u.valueL + F.v) x * φ.valueL x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (F.u.valueL + F.v)).integrable_mul (Lp.memLp φ.valueL)
    have hi2 : IntegrableOn (fun x ↦ (U : ℋ).u.valueL x * φ.valueL x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (U : ℋ).u.valueL).integrable_mul (Lp.memLp φ.valueL)
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
        (show TauCeti.W1p.gradient hu.flux = (F.u.valueL + F.v) - (U : ℋ).u.valueL by
          rw [hgrad_flux, hv_val]; abel)),
      Lp.coeFn_sub (F.u.valueL + F.v) (U : ℋ).u.valueL] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, sub_mul]
  have hm1 : wRep1 hu.moment = -(κ_r * (U : ℋ).u.derivOneL + κ_a * v₀.derivOneL) := by
    linarith [hU.moment_trace_one]
  have hf1 : wRep1 hu.flux =
      κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * (U : ℋ).u.evalOneL :=
    hU.flux_trace_one
  have hv1 : v₀.evalOneL = (U : ℋ).u.evalOneL - F.u.evalOneL := by
    have h1 := congrArg DegenerateH2Clamped.evalOneL hu_sub
    rw [map_sub] at h1
    linarith
  have hdv1 : v₀.derivOneL = (U : ℋ).u.derivOneL - F.u.derivOneL := by
    have h1 := congrArg DegenerateH2Clamped.derivOneL hu_sub
    rw [map_sub] at h1
    linarith
  have hw1 : wRep1 w₀ =
      ((U : ℋ).u.evalOneL - F.u.evalOneL) * Real.exp (-τ) +
        τ * ∫ r in Ioo (0 : ℝ) 1, Real.exp ((r - 1) * τ) * F.w r := by
    rw [hw_sol, wRep1_transportResolvent, hv1]
  have hcomm :
      ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (U : ℋ).u.derivL x * φ.derivL x =
        ∫ x in Ioo (0 : ℝ) 1,
          qRep q (projIcc 0 1 zero_le_one x) * ((U : ℋ).u.derivL x * φ.derivL x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  rw [resolventBilin_apply, resolventRHS_apply, resolventLambda1_apply, resolventLambda2_apply,
    resolventLambda3_apply, resolventLambda4_apply]
  rw [hgrad_int] at hibp
  rw [hm1, hf1, hv1, hdv1, hw1] at hibp
  rw [← hcomm]
  ring_nf at hibp ⊢
  linarith [hibp]

end ForwardResolvent

/-! ### 2. Literal Domain `D_lit(𝔸)` (`eq:22`–`eq:23`) and Connection to `beamOperator` -/

section LiteralDomain

variable {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf) {q₀ q₁ q₂ : ℝ}
  (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_r κ_v κ_b κ_a κ_d γ τ : ℝ)
  (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ)

/-- Literal domain membership predicate from `eq:22`–`eq:23` (`a2.tex:358–369`), requiring
`U.u ∈ Q_{σ,0}(0, 1)` (`σ u'' ∈ H^2(0, 1)`), `v₀ ∈ H_{σ,0}^2(0, 1)`, `w₀ ∈ H^1(0, 1)`,
distributional `acc = (q u')' - (σ u'')'' ∈ L²(0, 1)`, and the three boundary laws. -/
def InLiteralBeamOperatorDomain
    (U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ) : Prop :=
  ∃ (M M' : W1H1) (v₀ : BeamH2Zero hσ) (w₀ : W1H1)
    (acc : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
    TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL U.u ∧
    TauCeti.W1p.value M' = TauCeti.W1p.gradient M ∧
    InQSigmaZero (BeamH2Zero.toBeamH2L U.u) ∧
    v₀.valueL = U.v ∧
    TauCeti.W1p.value w₀ = U.w ∧
    (∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1, acc x * (φ : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.value M' x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x) *
            deriv (φ : ℝ → ℝ) x) ∧
    wRep0 w₀ = v₀.evalOneL ∧
    -wRep1 M = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL ∧
    wRep1 M' - qAt1 q * U.u.derivOneL =
      κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL

/-- Operator image `𝔸_lit U` associated with a witness of `InLiteralBeamOperatorDomain`. -/
def literalBeamOperatorImage
    {U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ}
    (hU : InLiteralBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ :=
  ⟨hU.choose_spec.choose_spec.choose,
    hU.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    -(τ⁻¹) • TauCeti.W1p.gradient hU.choose_spec.choose_spec.choose_spec.choose⟩

private lemma beamH2Zero_derivL_ae_eq_derivRep {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (u : BeamH2Zero hσ) :
    (u.derivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u.derivRep := by
  rw [DegenerateH2Clamped.derivL_eq, DegenerateH2Clamped.derivRep_def]
  exact DegenerateH2.derivL_ae_eq_derivRep u.toDegenerateH2L

private lemma w1h1_value_add_rd (x y : W1H1) :
    TauCeti.W1p.value (x + y) = TauCeti.W1p.value x + TauCeti.W1p.value y := by
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_add_rd (x y : W1H1) :
    TauCeti.W1p.gradient (x + y) = TauCeti.W1p.gradient x + TauCeti.W1p.gradient y := by
  rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Every element of `InLiteralBeamOperatorDomain` lies in the repaired `beamOperatorDomain` and
agrees with `beamOperator` at that state. -/
theorem inBeamOperatorDomain_of_inLiteral
    {U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ}
    (hU : InLiteralBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    ∃ hdom : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U,
      beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
          ⟨U, (mem_beamOperator_domain_iff U).mpr hdom⟩ =
        literalBeamOperatorImage hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hU := by
  have hU0 := hU
  obtain ⟨M, M', v₀, w₀, acc, hM, hM', _, hv, hw, hacc, htr, hm, hf⟩ := hU0
  obtain ⟨S, hS⟩ := exists_w1h1_gradient_eq (-acc)
  have hS_neg : TauCeti.W1p.gradient S = -acc := hS
  let fDiff : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    TauCeti.W1p.value M' - mulAxialL q U.u.derivL - TauCeti.W1p.value S
  have hloc : LocallyIntegrableOn (fDiff : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.Lp.locallyIntegrableOn _ one_le_two
  have hconst_int : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x, deriv ψ x • fDiff x = 0 := by
    intro ψ hψ hψs
    let ψTest : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
      ⟨ψ, hψ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
        (hψs.trans Ioo_subset_Icc_self), hψs⟩
    have hψ_ae := hacc ψTest
    have hS_ibp := integral_w1h1_gradient_mul_testFunction S ψTest
    rw [hS_neg] at hS_ibp
    have hS_neg_int :
        ∫ x in Ioo (0 : ℝ) 1, (-acc) x * (ψTest : ℝ → ℝ) x =
          -∫ x in Ioo (0 : ℝ) 1, acc x * (ψTest : ℝ → ℝ) x := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg acc] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    rw [hS_neg_int] at hS_ibp
    have hts : tsupport (deriv ψ) ⊆ Ioo (0 : ℝ) 1 :=
      (tsupport_deriv_subset (f := ψ)).trans hψs
    have hcompl : ∀ x ∉ Ioo (0 : ℝ) 1, deriv ψ x • fDiff x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hts hmem)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hdiff_split :
        ∫ x in Ioo (0 : ℝ) 1, deriv ψ x • fDiff x =
          (∫ x in Ioo (0 : ℝ) 1,
              (TauCeti.W1p.value M' x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x) *
                deriv (ψTest : ℝ → ℝ) x) -
            ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value S x * deriv (ψTest : ℝ → ℝ) x := by
      have hi1 : IntegrableOn
          (fun x ↦ (TauCeti.W1p.value M' - mulAxialL q U.u.derivL) x *
            deriv (ψTest : ℝ → ℝ) x)
          (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp (TauCeti.W1p.value M' - mulAxialL q U.u.derivL)).integrable_mul
          (ContinuousOn.memLp_restrict_of_subset_isCompact
            ((hψ.continuous_deriv (by simp)).continuousOn) isCompact_Icc measurableSet_Ioo
            Ioo_subset_Icc_self 2)
      have hi2 : IntegrableOn (fun x ↦ TauCeti.W1p.value S x * deriv (ψTest : ℝ → ℝ) x)
          (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp (TauCeti.W1p.value S)).integrable_mul
          (ContinuousOn.memLp_restrict_of_subset_isCompact
            ((hψ.continuous_deriv (by simp)).continuousOn) isCompact_Icc measurableSet_Ioo
            Ioo_subset_Icc_self 2)
      have h1 :
          ∫ x in Ioo (0 : ℝ) 1,
              (TauCeti.W1p.value M' - mulAxialL q U.u.derivL) x * deriv (ψTest : ℝ → ℝ) x =
            ∫ x in Ioo (0 : ℝ) 1,
              (TauCeti.W1p.value M' x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x) *
                deriv (ψTest : ℝ → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value M') (mulAxialL q U.u.derivL),
          coeFn_mulAxialL q U.u.derivL] with x hs hm
        rw [hs, Pi.sub_apply, hm]
      rw [← h1, ← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value M' - mulAxialL q U.u.derivL)
          (TauCeti.W1p.value S)] with x hx1
      change deriv ψ x * fDiff x = _
      rw [hx1, Pi.sub_apply, show (ψTest : ℝ → ℝ) = ψ from rfl]
      ring
    linarith [hdiff_split, hψ_ae, hS_ibp]
  obtain ⟨c₀, hc₀⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hconst_int
  let flux : W1H1 := S + w1h1Affine c₀ 0
  have hflx_val : TauCeti.W1p.value flux = TauCeti.W1p.gradient M - mulAxialL q U.u.derivL := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value S) (TauCeti.W1p.value (w1h1Affine c₀ 0)),
      value_w1h1Affine_ae c₀ 0, hc₀,
      Lp.coeFn_sub (TauCeti.W1p.value M' - mulAxialL q U.u.derivL) (TauCeti.W1p.value S),
      Lp.coeFn_sub (TauCeti.W1p.value M') (mulAxialL q U.u.derivL),
      Lp.coeFn_sub (TauCeti.W1p.gradient M) (mulAxialL q U.u.derivL)] with x ha hw hc hs1 hs2 hs3
    have hval_add : TauCeti.W1p.value flux =
        TauCeti.W1p.value S + TauCeti.W1p.value (w1h1Affine c₀ 0) :=
      w1h1_value_add_rd S (w1h1Affine c₀ 0)
    rw [hval_add, ha, Pi.add_apply, hw, hs3, Pi.sub_apply, ← hM']
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply] at hc
    linarith
  have hflx_grad : TauCeti.W1p.gradient flux = -acc := by
    have hzero : Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ) = 0 :=
      Lp.ext ((Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ)).trans
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm)
    rw [show flux = S + w1h1Affine c₀ 0 from rfl, w1h1_gradient_add_rd, gradient_w1h1Affine,
      hzero, add_zero]
    exact hS_neg
  have hu_mem : InQSigmaQZero q U.u := InQSigmaQZero.intro M flux hM hflx_val
  have hM_eq : hu_mem.moment = M := hu_mem.moment_eq hM
  have hflx_eq : hu_mem.flux = flux := hu_mem.flux_eq (by rw [hM_eq]; exact hflx_val)
  have hflx_rep1 : wRep1 hu_mem.flux = wRep1 M' - qAt1 q * U.u.derivOneL := by
    have hflx_cont : ContinuousOn
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one hu_mem.flux
          (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
      ((TauCeti.W1p.intervalRepresentativeL zero_lt_one hu_mem.flux).continuous.comp
        continuous_projIcc).continuousOn
    have hrhs_cont : ContinuousOn
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M' (projIcc 0 1 zero_le_one x) -
          qRep q (projIcc 0 1 zero_le_one x) * U.u.derivRep x) (Ioc (0 : ℝ) 1) := by
      have hM'c : ContinuousOn
          (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M'
            (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
        ((TauCeti.W1p.intervalRepresentativeL zero_lt_one M').continuous.comp
          continuous_projIcc).continuousOn
      have hqc : ContinuousOn
          (fun x ↦ qRep q (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
        ((qRep q).continuous.comp continuous_projIcc).continuousOn
      have hduc : ContinuousOn U.u.derivRep (Ioc (0 : ℝ) 1) := by
        rw [DegenerateH2Clamped.derivRep_def]
        exact DegenerateH2.continuousOn_derivRep_Ioc U.u.toDegenerateH2L
      exact hM'c.sub (hqc.mul hduc)
    have hae_eq :
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one hu_mem.flux
            (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M'
            (projIcc 0 1 zero_le_one x) -
            qRep q (projIcc 0 1 zero_le_one x) * U.u.derivRep x := by
      have hflx_sub : (TauCeti.W1p.value hu_mem.flux : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
          fun x ↦ TauCeti.W1p.value M' x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x := by
        have hflx_lp : TauCeti.W1p.value hu_mem.flux =
            TauCeti.W1p.value M' - mulAxialL q U.u.derivL := by
          rw [hu_mem.value_flux, hM_eq, ← hM']
        filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
            hflx_lp),
          Lp.coeFn_sub (TauCeti.W1p.value M') (mulAxialL q U.u.derivL),
          coeFn_mulAxialL q U.u.derivL] with x h1 h2 h3
        rw [h1, h2, Pi.sub_apply, h3]
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one hu_mem.flux,
        hflx_sub, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one M',
        beamH2Zero_derivL_ae_eq_derivRep U.u] with x hfx1 hfx2 hmx hdx
      rw [← hfx1, hfx2, hmx, hdx]
    have hpt := (Measure.eqOn_open_of_ae_eq hae_eq isOpen_Ioo
      (hflx_cont.mono Ioo_subset_Ioc_self)
      (hrhs_cont.mono Ioo_subset_Ioc_self)).of_subset_closure
      hflx_cont hrhs_cont Ioo_subset_Ioc_self
      (by rw [closure_Ioo zero_ne_one]; exact Ioc_subset_Icc_self)
    have h1 := hpt (right_mem_Ioc.mpr zero_lt_one)
    simp only [projIcc_right zero_le_one] at h1
    rw [wRep1_apply, wRep1_apply, qAt1_apply]
    have hd1 : U.u.derivRep 1 = U.u.derivOneL := by
      rw [DegenerateH2Clamped.derivRep_apply, DegenerateH2Clamped.derivOneL_eq]
      exact DegenerateH2.derivRep_one U.u.toDegenerateH2L
    rwa [← hd1]
  have hm' : -wRep1 hu_mem.moment = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL := by
    rw [hM_eq]; exact hm
  have hf' : wRep1 hu_mem.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL := by
    rw [hflx_rep1]; exact hf
  have hdom := InBeamOperatorDomain.intro hu_mem v₀ w₀ hv hw htr hm' hf'
  let M_c := hU.choose
  let M'_c := hU.choose_spec.choose
  let v₀_c := hU.choose_spec.choose_spec.choose
  let w₀_c := hU.choose_spec.choose_spec.choose_spec.choose
  let acc_c := hU.choose_spec.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨hM_c, hM'_c, _, hv_c, hw_c, hacc_c, _, _, _⟩ :=
    hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hv₀_eq : v₀ = v₀_c := by
    apply DegenerateH2Clamped.ext
    apply DegenerateH2.valueL_injective
    dsimp only [v₀_c]
    simpa only [DegenerateH2Clamped.valueL_eq] using hv.trans hv_c.symm
  have hM_eq_c : M_c = M := TauCeti.W1p.ext_value (hM_c.trans hM.symm)
  have hM'_eq_c : M'_c = M' := by
    apply TauCeti.W1p.ext_value
    dsimp only [M'_c]
    rw [hM'_c]
    change TauCeti.W1p.gradient M_c = _
    rw [hM_eq_c, hM']
  have hacc_eq_c : acc = acc_c := lp_eq_of_forall_integral_testFunction fun φ ↦ by
    rw [hacc φ]
    dsimp only [acc_c]
    rw [hacc_c φ]
    change ∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.value M' x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x) *
          deriv (φ : ℝ → ℝ) x =
      ∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.value M'_c x - qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x) *
          deriv (φ : ℝ → ℝ) x
    rw [hM'_eq_c]
  have hw₀_eq : w₀ = w₀_c := TauCeti.W1p.ext_value (hw.trans hw_c.symm)
  refine ⟨hdom, ?_⟩
  apply BeamEnergySpace.ext
  · rw [beamOperator_apply_u]
    exact (hdom.velocityH2_eq hv).trans hv₀_eq
  · rw [beamOperator_apply_v]
    have hflx_eq2 : hdom.inQSigmaQZero.flux = flux :=
      hdom.inQSigmaQZero.flux_eq (by rw [hdom.inQSigmaQZero.moment_eq hM]; exact hflx_val)
    change -TauCeti.W1p.gradient hdom.inQSigmaQZero.flux = _
    rw [hflx_eq2, hflx_grad, neg_neg]
    exact hacc_eq_c
  · rw [beamOperator_apply_w, hdom.delayH1_eq hw, hw₀_eq]
    rfl

end LiteralDomain

/-! ### 3. Concrete Weakly Degenerate Counterexample to `Q_{σ,0}` Resolvent Regularity -/

section CounterexampleWD

private def ceDelta (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma ceDelta_pos (n : ℕ) : 0 < ceDelta n := by
  dsimp [ceDelta]; positivity

private def ceG (n : ℕ) (t : ℝ) : ℝ :=
  (max t 0 + ceDelta n) ^ (-(1 / 2 : ℝ)) + t / 3

private lemma ceG_continuous (n : ℕ) : Continuous (ceG n) := by
  refine Continuous.add ?_ (continuous_id.div_const 3)
  refine ((continuous_id.max continuous_const).add continuous_const).rpow_const fun t ↦ Or.inl ?_
  have h0 : 0 < ceDelta n := ceDelta_pos n
  dsimp only [Pi.add_apply, id_eq]
  linarith [le_max_right t 0]

private def ceDU (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ceG n t

private lemma hasDerivAt_ceDU (n : ℕ) (x : ℝ) : HasDerivAt (ceDU n) (ceG n x) x :=
  intervalIntegral.integral_hasDerivAt_right ((ceG_continuous n).intervalIntegrable _ _)
    ((ceG_continuous n).stronglyMeasurableAtFilter _ _) (ceG_continuous n).continuousAt

private def ceU (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ceDU n t

private lemma ceU_zero (n : ℕ) : ceU n 0 = 0 := intervalIntegral.integral_same

private lemma hasDerivAt_ceU (n : ℕ) (x : ℝ) : HasDerivAt (ceU n) (ceDU n x) x := by
  have hc : Continuous (ceDU n) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_ceDU n y).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma deriv_ceU_zero (n : ℕ) : deriv (ceU n) 0 = 0 := by
  rw [(hasDerivAt_ceU n 0).deriv, ceDU, intervalIntegral.integral_same]

private lemma contDiff_ceU (n : ℕ) : ContDiff ℝ 2 (ceU n) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ceU n x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hd : deriv (ceU n) = ceDU n := funext fun x ↦ (hasDerivAt_ceU n x).deriv
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ceDU n x).differentiableAt, ?_⟩
  have hd2 : deriv (ceDU n) = ceG n := funext fun x ↦ (hasDerivAt_ceDU n x).deriv
  rw [hd2]
  exact ceG_continuous n

private lemma ceDU_formula {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ceDU n x = 2 * ((x + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ)) + x ^ 2 / 6 := by
  let F : ℝ → ℝ := fun t ↦
    2 * ((t + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ)) + t ^ 2 / 6
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F (ceG n t) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht0 : 0 ≤ t := ht.1
    have hpos : 0 < t + ceDelta n := lt_of_lt_of_le (ceDelta_pos n) (by linarith)
    have h1 : HasDerivAt (fun y : ℝ ↦ y + ceDelta n) 1 t := (hasDerivAt_id' t).add_const (ceDelta n)
    have h2 := HasDerivAt.rpow_const (p := (1 / 2 : ℝ)) h1 (Or.inl hpos.ne')
    have h3 : HasDerivAt
        (fun y : ℝ ↦ 2 * ((y + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ)))
        (2 * (1 * (1 / 2 : ℝ) * (t + ceDelta n) ^ ((1 / 2 : ℝ) - 1))) t :=
      (h2.sub_const _).const_mul 2
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 6) ((2 * t ^ 1) / 6) t :=
      (hasDerivAt_pow 2 t).div_const 6
    refine (h3.add h4).congr_deriv ?_
    rw [ceG, max_eq_left ht0]
    norm_num [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  have hint : IntervalIntegrable (ceG n) volume 0 x := (ceG_continuous n).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [ceDU, hftc]
  dsimp only [F]
  norm_num

private lemma ceDU_limit_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |ceDU n x - (2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6)| ≤ 2 * (ceDelta n) ^ (1 / 2 : ℝ) := by
  rw [ceDU_formula hx n]
  have hδ : 0 < ceDelta n := ceDelta_pos n
  have hle : x ^ (1 / 2 : ℝ) ≤ (x + ceDelta n) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have hsub : (x + ceDelta n) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + (ceDelta n) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hδ.le, Real.sq_sqrt (by linarith : 0 ≤ x + ceDelta n),
      Real.sqrt_nonneg x, Real.sqrt_nonneg (ceDelta n), Real.sqrt_nonneg (x + ceDelta n)]
  have hab : |(x + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ) - x ^ (1 / 2 : ℝ)| ≤
      (ceDelta n) ^ (1 / 2 : ℝ) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    |2 * ((x + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ)) + x ^ 2 / 6 -
        (2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6)|
      = 2 * |(x + ceDelta n) ^ (1 / 2 : ℝ) - (ceDelta n) ^ (1 / 2 : ℝ) - x ^ (1 / 2 : ℝ)| := by
          rw [show (2 : ℝ) = |(2 : ℝ)| by norm_num, ← abs_mul]; congr 1; ring
    _ ≤ 2 * (ceDelta n) ^ (1 / 2 : ℝ) := by gcongr

private lemma ceDelta_tendsto_zero : Tendsto ceDelta atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma rpow_neg_half_error_tendsto_zero :
    Tendsto
      (fun n : ℕ ↦
        ∫ x in Ioo (0 : ℝ) 1,
          4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
      atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    if x ∈ Ioo (0 : ℝ) 1 then
      4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2
    else 0
  let bound : ℝ → ℝ := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then 4 * x ^ (-(1 / 2 : ℝ)) else 0
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro n
    have hc : ContinuousOn
        (fun x : ℝ ↦
          4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
        (Ioo (0 : ℝ) 1) := by
      refine (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (by norm_num))).mul (((ContinuousOn.rpow_const
          (continuousOn_id.add continuousOn_const) fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1, ceDelta_pos n])).sub
          (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl hx.1.ne')).pow 2)
    exact (ContinuousOn.aestronglyMeasurable hc measurableSet_Ioo).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only [F]; simp only [hx, ↓reduceIte])
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hii : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4
    have hioo : IntegrableOn (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii
    exact hioo.congr_fun (fun x hx ↦ by dsimp only [bound]; simp only [hx, ↓reduceIte])
      measurableSet_Ioo
  have hF_le : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖F n x‖ ≤ bound x := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hδ : 0 < ceDelta n := ceDelta_pos n
    have hnn : 0 ≤ (x + ceDelta n) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hle : (x + ceDelta n) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
    have hsq : ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        (x ^ (-(1 / 2 : ℝ))) ^ 2 := by
      nlinarith
    have hpow : x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hpos_val : 0 ≤ 4 * x ^ (1 / 2 : ℝ) *
        ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (sq_nonneg _)
    simp only [F, bound, hx, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg hpos_val]
    calc
      4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2
        ≤ 4 * x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = 4 * x ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hpow]
  have hlim : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [F, hx, ↓reduceIte]
    have hx0 : 0 < x := hx.1
    have ht1 : Tendsto (fun n ↦ x + ceDelta n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add ceDelta_tendsto_zero
    have ht2 : Tendsto (fun n ↦ (x + ceDelta n) ^ (-(1 / 2 : ℝ))) atTop (𝓝 (x ^ (-(1 / 2 : ℝ)))) :=
      (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne')).tendsto.comp ht1
    have ht3 : Tendsto (fun n ↦ ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
        atTop (𝓝 0) := by
      have hsub := (ht2.sub (tendsto_const_nhds (x := x ^ (-(1 / 2 : ℝ))))).pow 2
      simpa [sub_self] using hsub
    have hmul := (tendsto_const_nhds (x := 4 * x ^ (1 / 2 : ℝ))).mul ht3
    simpa [mul_zero] using hmul
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_le hlim
  simp only [MeasureTheory.integral_zero] at hdct
  refine hdct.congr fun n ↦ integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  dsimp only [F]; simp only [hx, ↓reduceIte]

private lemma exists_w1h1_of_contDiff_rd {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ F : W1H1,
      (∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one F t = f t.1) ∧
      TauCeti.W1p.value F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
  have hac : AbsolutelyContinuousOnInterval f 0 1 := hf.contDiffOn.absolutelyContinuousOnInterval
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmem : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont_d.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨F, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  let fCont : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one F = fCont := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one F fCont).2
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; rfl
  exact ⟨F, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, hgrad⟩

private lemma hasDerivAt_max_zero_rpow_rd {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ p) (p * max x 0 ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy ↦ by simp [max_eq_right hy.le, Real.zero_rpow hp0.ne']
    rw [max_eq_right hx.le, Real.zero_rpow hp1.ne', mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hp1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, Real.zero_rpow hp0.ne', sub_zero]
    have hcont : Continuous (fun y : ℝ ↦ max y 0 ^ (p - 1)) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp1.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hcont.continuousAt.continuousWithinAt.tendsto.trans_eq
          (congrArg 𝓝 (by simp [Real.zero_rpow hp1.ne'])))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [zero_add, max_eq_right hlt.le, Real.zero_rpow hp0.ne', smul_zero, norm_zero]
      exact Real.rpow_nonneg le_rfl (p - 1)
    · rw [zero_add, max_eq_left hgt.le, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos hgt, abs_of_nonneg (Real.rpow_nonneg hgt.le _), inv_mul_eq_div]
      have hsub : t ^ p / t = t ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hgt, Real.rpow_one]
        field_simp [hgt.ne']
      rw [hsub]
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p :=
      (eventually_gt_nhds hx).mono fun y (hy : 0 < y) ↦ by simp [max_eq_left hy.le]
    rw [max_eq_left hx.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev

private lemma contDiff_one_moment_model :
    ContDiff ℝ 1 (fun x : ℝ ↦ (4 : ℝ) + (4 / 3) * max x 0 ^ ((3 : ℝ) / 2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_max_zero_rpow_rd (by norm_num : (1 : ℝ) < 3 / 2) x).const_mul
    (4 / 3)).const_add 4 |>.differentiableAt, ?_⟩
  have hd : deriv (fun x : ℝ ↦ (4 : ℝ) + (4 / 3) * max x 0 ^ ((3 : ℝ) / 2)) =
      fun x : ℝ ↦ 2 * max x 0 ^ ((1 : ℝ) / 2) := by
    ext x
    have h := (((hasDerivAt_max_zero_rpow_rd (by norm_num : (1 : ℝ) < 3 / 2) x).const_mul
      (4 / 3)).const_add 4).deriv
    rw [h]
    norm_num; ring
  rw [hd]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (by norm_num))

private lemma lp_norm_sq_eq_integral_sq (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma lp_integrable_sq (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun x ↦ (f x) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hi := (Lp.memLp f).norm.integrable_sq
  refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

/-- Explicit `H_{σ,0}^2(0, 1)` state for `σ(x) = 4 x^{1/2}`, `q(x) = 1` lying in the repaired
domain `Q_{σ,q,0}(0, 1)` while failing `InQSigma` (`σ u'' ∉ H^2(0, 1)`). -/
private theorem exists_wd_qsigmaqzero_not_qsigma :
    ∃ u₀ : BeamH2Zero (isWeaklyDegenerate_degPowerWeight
        (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).isDegenerateWeight,
      InQSigmaQZero (axialForceConst 1) u₀ ∧ ¬ InQSigma (BeamH2Zero.toBeamH2L u₀) := by
  let σ := degPowerWeight 4 (1 / 2)
  have hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hσ : IsDegenerateWeight σ := hwd.isDegenerateWeight
  let uSeq : ℕ → BeamH2Zero hσ := fun n ↦
    DegenerateH2Clamped.ofContDiff hσ (ceU n) (contDiff_ceU n) (ceU_zero n) (deriv_ceU_zero n)
  have hder_ae : ∀ n : ℕ,
      (uSeq n).derivL =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ceDU n := by
    intro n
    rw [DegenerateH2Clamped.derivL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
    filter_upwards [DegenerateH2.derivL_ofContDiff_ae hσ (ceU n) (contDiff_ceU n)] with x hx
    rw [hx, (hasDerivAt_ceU n x).deriv]
  have hsd_ae : ∀ n : ℕ,
      (uSeq n).weightedSecondDerivL =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ Real.sqrt (σ x) * ceG n x := by
    intro n
    rw [DegenerateH2Clamped.weightedSecondDerivL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
    filter_upwards [DegenerateH2.weightedSecondDerivL_ofContDiff_ae hσ (ceU n) (contDiff_ceU n)]
      with x hx
    rw [hx, show deriv (deriv (ceU n)) x = ceG n x by
      rw [show deriv (ceU n) = ceDU n from funext fun y ↦ (hasDerivAt_ceU n y).deriv]
      exact (hasDerivAt_ceDU n x).deriv]
  have hint_single : ∀ k : ℕ, Integrable (fun x ↦
      4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta k) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro k
    have hc : ContinuousOn (fun x : ℝ ↦ 4 * x ^ (1 / 2 : ℝ) *
        ((x + ceDelta k) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) (Ioo (0 : ℝ) 1) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (by norm_num))).mul (((ContinuousOn.rpow_const
          (continuousOn_id.add continuousOn_const) fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1, ceDelta_pos k])).sub
          (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl hx.1.ne')).pow 2)
    have hii : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4
    have hbound : IntegrableOn (fun x : ℝ ↦ 4 * x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii
    refine hbound.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hnn : 0 ≤ (x + ceDelta k) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith [ceDelta_pos k]) _
    have hle : (x + ceDelta k) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith [ceDelta_pos k]) (by norm_num)
    have hsq : ((x + ceDelta k) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        (x ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
    have hpow : x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    have hp : 0 ≤ 4 * x ^ (1 / 2 : ℝ) *
        ((x + ceDelta k) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    calc
      4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta k) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2
        ≤ 4 * x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = 4 * x ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hpow]
  have hcauchy : CauchySeq uSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have herr_lim : Tendsto (fun n : ℕ ↦
        ∫ x in Ioo (0 : ℝ) 1,
          4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
        atTop (𝓝 0) := rpow_neg_half_error_tendsto_zero
    have htot : Tendsto (fun n : ℕ ↦
        (3 / 2 : ℝ) * (16 * ceDelta n) +
          2 * ∫ x in Ioo (0 : ℝ) 1,
            4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_const_nhds.mul ceDelta_tendsto_zero)).add (tendsto_const_nhds.mul herr_lim)
    obtain ⟨N, hN⟩ :=
      (htot.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4))).exists_forall_of_atTop
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn' := hN n hn
    have hm' := hN m hm
    have hnorm_le :=
      DegenerateH2Clamped.norm_sq_le_three_halves_derivL_add_weightedSecondDerivL (uSeq n - uSeq m)
    have hrpow_sq : ∀ k : ℕ, ((ceDelta k) ^ (1 / 2 : ℝ)) ^ 2 = ceDelta k := fun k ↦ by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (ceDelta_pos k).le]
    have hd_sq : ‖(uSeq n - uSeq m).derivL‖ ^ 2 ≤ 16 * ceDelta n + 16 * ceDelta m := by
      rw [lp_norm_sq_eq_integral_sq (uSeq n - uSeq m).derivL]
      have hpt : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          ((uSeq n - uSeq m).derivL x) ^ 2 ≤ 16 * ceDelta n + 16 * ceDelta m := by
        filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
            (map_sub DegenerateH2Clamped.derivL (uSeq n) (uSeq m))),
          Lp.coeFn_sub (uSeq n).derivL (uSeq m).derivL,
          hder_ae n, hder_ae m, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hdn hdm hx
        rw [h1, h2, Pi.sub_apply, hdn, hdm]
        have b1 := ceDU_limit_bound hx.1.le n
        have b2 := ceDU_limit_bound hx.1.le m
        have b12 : |ceDU n x - ceDU m x| ≤
            2 * (ceDelta n) ^ (1 / 2 : ℝ) + 2 * (ceDelta m) ^ (1 / 2 : ℝ) := by
          linarith [abs_sub_le (ceDU n x) (2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6) (ceDU m x),
            abs_sub_comm (ceDU m x) (2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6)]
        have hsq : (ceDU n x - ceDU m x) ^ 2 ≤
            (2 * (ceDelta n) ^ (1 / 2 : ℝ) + 2 * (ceDelta m) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← sq_abs (ceDU n x - ceDU m x)]
          exact pow_le_pow_left₀ (abs_nonneg _) b12 2
        have hsq' : (2 * (ceDelta n) ^ (1 / 2 : ℝ) + 2 * (ceDelta m) ^ (1 / 2 : ℝ)) ^ 2 ≤
            16 * ceDelta n + 16 * ceDelta m := by
          nlinarith [sq_nonneg (2 * (ceDelta n) ^ (1 / 2 : ℝ) - 2 * (ceDelta m) ^ (1 / 2 : ℝ)),
            hrpow_sq n, hrpow_sq m]
        exact hsq.trans hsq'
      have hint_lhs := lp_integrable_sq (uSeq n - uSeq m).derivL
      have hint_rhs : Integrable (fun _ : ℝ ↦ 16 * ceDelta n + 16 * ceDelta m)
          (volume.restrict (Ioo (0 : ℝ) 1)) := integrable_const _
      refine (integral_mono_ae hint_lhs hint_rhs hpt).trans_eq ?_
      rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have hsd_sq : ‖(uSeq n - uSeq m).weightedSecondDerivL‖ ^ 2 ≤
        2 * (∫ x in Ioo (0 : ℝ) 1,
            4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) +
          2 * (∫ x in Ioo (0 : ℝ) 1,
            4 * x ^ (1 / 2 : ℝ) * ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) := by
      rw [lp_norm_sq_eq_integral_sq (uSeq n - uSeq m).weightedSecondDerivL]
      have hsum_int : Integrable (fun x ↦
          2 * (4 * x ^ (1 / 2 : ℝ) *
              ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) +
            2 * (4 * x ^ (1 / 2 : ℝ) *
              ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ((hint_single n).const_mul 2).add ((hint_single m).const_mul 2)
      have hpt : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          ((uSeq n - uSeq m).weightedSecondDerivL x) ^ 2 ≤
            2 * (4 * x ^ (1 / 2 : ℝ) *
                ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) +
              2 * (4 * x ^ (1 / 2 : ℝ) *
                ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) := by
        filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
            (map_sub DegenerateH2Clamped.weightedSecondDerivL (uSeq n) (uSeq m))),
          Lp.coeFn_sub (uSeq n).weightedSecondDerivL (uSeq m).weightedSecondDerivL,
          hsd_ae n, hsd_ae m, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hsn hsm hx
        rw [h1, h2, Pi.sub_apply, hsn, hsm]
        have hσx : σ x = 4 * x ^ (1 / 2 : ℝ) := degPowerWeight_of_nonneg 4 (1 / 2) hx.1.le
        have hσ_nn : 0 ≤ σ x := hσ.nonneg_of_mem_Icc (Ioo_subset_Icc_self hx)
        have hdiff : ceG n x - ceG m x =
            ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) -
              ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) := by
          dsimp [ceG]; rw [max_eq_left hx.1.le]; ring
        rw [← mul_sub, mul_pow, Real.sq_sqrt hσ_nn, hσx, hdiff]
        have hsq :
            (((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) -
                ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ)))) ^ 2 ≤
              2 * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 +
                2 * ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 := by
          nlinarith [sq_nonneg (((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) +
            ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))))]
        calc
          4 * x ^ (1 / 2 : ℝ) * _ ^ 2
            ≤ 4 * x ^ (1 / 2 : ℝ) *
                (2 * ((x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2 +
                  2 * ((x + ceDelta m) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _))
          _ = _ := by ring
      refine (integral_mono_ae (lp_integrable_sq _) hsum_int hpt).trans_eq ?_
      rw [integral_add ((hint_single n).const_mul 2) ((hint_single m).const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hdist_sq : dist (uSeq n) (uSeq m) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      linarith [sq_pos_of_pos hε]
    nlinarith [dist_nonneg (x := uSeq n) (y := uSeq m)]
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  let du0Fun : ℝ → ℝ := fun x ↦ 2 * max x 0 ^ (1 / 2 : ℝ) + x ^ 2 / 6
  have hdu0_cont : Continuous du0Fun :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr (by norm_num))).add ((continuous_id.pow 2).div_const 6)
  have hdu0_mem : MemLp du0Fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdu0_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let du0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hdu0_mem.toLp du0Fun
  have hdu0_tend : Tendsto (fun n ↦ (uSeq n).derivL) atTop (𝓝 du0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(uSeq n).derivL - du0‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ceDelta_tendsto_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      rw [lp_norm_sq_eq_integral_sq ((uSeq n).derivL - du0)]
      have hpt : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          (((uSeq n).derivL - du0) x) ^ 2 ≤ 4 * ceDelta n := by
        filter_upwards [Lp.coeFn_sub (uSeq n).derivL du0, hder_ae n, hdu0_mem.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hsub hdn hdu hx
        rw [hsub, Pi.sub_apply, hdn, hdu]
        dsimp only [du0Fun]
        rw [max_eq_left hx.1.le]
        have hb := ceDU_limit_bound hx.1.le n
        have hsq1 : (ceDU n x - (2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6)) ^ 2 ≤
            (2 * (ceDelta n) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have hsq2 : (2 * (ceDelta n) ^ (1 / 2 : ℝ)) ^ 2 = 4 * ceDelta n := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (ceDelta_pos n).le]; norm_num
        exact hsq1.trans_eq hsq2
      refine (integral_mono_ae (lp_integrable_sq _) (integrable_const _) hpt).trans_eq ?_
      rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have hnorm_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(uSeq n).derivL - du0‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Continuous.tendsto Real.continuous_sqrt 0 |>.comp hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_lim
  have hu0_du : u₀.derivL = du0 :=
    tendsto_nhds_unique ((DegenerateH2Clamped.derivL (hσ := hσ)).continuous.tendsto u₀ |>.comp hu₀)
      hdu0_tend
  have hu0_du_ae : (u₀.derivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * x ^ (1 / 2 : ℝ) + x ^ 2 / 6 := by
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hu0_du),
      hdu0_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    rw [h1, h2]
    dsimp only [du0Fun]
    rw [max_eq_left hx.1.le]
  let xi0Fun : ℝ → ℝ := fun x ↦
    if x ∈ Ioo (0 : ℝ) 1 then Real.sqrt (σ x) * (x ^ (-(1 / 2 : ℝ)) + x / 3) else 0
  have hxi0_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (σ x) * (x ^ (-(1 / 2 : ℝ)) + x / 3))
      (Ioo (0 : ℝ) 1) :=
    ((hσ.continuousOn_Icc.mono Ioo_subset_Icc_self).sqrt).mul
      ((continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne').add
        (continuousOn_id.div_const 3))
  have hxi0_aesm : AEStronglyMeasurable xi0Fun (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hxi0_cont.aestronglyMeasurable measurableSet_Ioo).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only [xi0Fun]; simp only [hx, ↓reduceIte])
  have hxi0_sq_int : Integrable (fun x ↦ ‖xi0Fun x‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hii : IntervalIntegrable (fun x : ℝ ↦ 2 * (4 * x ^ (-(1 / 2 : ℝ))) + 8) volume 0 1 :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4 |>.const_mul 2).add
        intervalIntegrable_const
    have hbd : IntegrableOn (fun x : ℝ ↦ 2 * (4 * x ^ (-(1 / 2 : ℝ))) + 8)
        (Ioo (0 : ℝ) 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii
    refine hbd.mono' (hxi0_aesm.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hσx : σ x = 4 * x ^ (1 / 2 : ℝ) := degPowerWeight_of_nonneg 4 (1 / 2) hx0.le
    have hσ_le : σ x ≤ 4 := by
      rw [hσx]
      have : x ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hx0.le hx.2.le (by norm_num)
      linarith [show (1 : ℝ) ^ (1 / 2 : ℝ) = 1 by norm_num]
    have hpow : x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    have hsq1 : (Real.sqrt (σ x) * (x ^ (-(1 / 2 : ℝ)) + x / 3)) ^ 2 ≤
        2 * (4 * x ^ (-(1 / 2 : ℝ))) + 8 := by
      have ha : 0 ≤ σ x := hσ.nonneg_of_mem_Icc (Ioo_subset_Icc_self hx)
      calc
        (Real.sqrt (σ x) * (x ^ (-(1 / 2 : ℝ)) + x / 3)) ^ 2
          = σ x * (x ^ (-(1 / 2 : ℝ)) + x / 3) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
        _ ≤ σ x * (2 * (x ^ (-(1 / 2 : ℝ))) ^ 2 + 2 * (x / 3) ^ 2) := by
            gcongr; nlinarith [sq_nonneg (x ^ (-(1 / 2 : ℝ)) - x / 3)]
        _ = 2 * (σ x * (x ^ (-(1 / 2 : ℝ))) ^ 2) + 2 * σ x * (x / 3) ^ 2 := by ring
        _ ≤ 2 * (4 * x ^ (-(1 / 2 : ℝ))) + 8 := by
            rw [hσx, mul_assoc, hpow]
            have hxb : (x / 3) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
            have hσb : 0 ≤ 4 * x ^ (1 / 2 : ℝ) :=
              mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)
            nlinarith [show σ x ≤ 4 from hσx ▸ hσ_le]
    dsimp only [xi0Fun]
    simp only [hx, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq1
  have hxi0_mem : MemLp xi0Fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hxi0_aesm).mpr (by
      simpa [Real.norm_eq_abs, sq_abs] using hxi0_sq_int)
  let xi0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hxi0_mem.toLp xi0Fun
  have hxi0_tend : Tendsto (fun n ↦ (uSeq n).weightedSecondDerivL) atTop (𝓝 xi0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend :
        Tendsto (fun n : ℕ ↦ ‖(uSeq n).weightedSecondDerivL - xi0‖ ^ 2) atTop (𝓝 0) := by
      refine rpow_neg_half_error_tendsto_zero.congr fun n ↦ ?_
      rw [lp_norm_sq_eq_integral_sq ((uSeq n).weightedSecondDerivL - xi0)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uSeq n).weightedSecondDerivL xi0, hsd_ae n,
        hxi0_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hsub hsn hxi hx
      rw [hsub, Pi.sub_apply, hsn, hxi]
      dsimp only [xi0Fun]
      simp only [hx, ↓reduceIte]
      rw [← mul_sub, mul_pow, Real.sq_sqrt (hσ.nonneg_of_mem_Icc (Ioo_subset_Icc_self hx))]
      dsimp only [σ]
      rw [degPowerWeight_of_nonneg 4 (1 / 2) hx.1.le]
      have hdiff : ceG n x - (x ^ (-(1 / 2 : ℝ)) + x / 3) =
          (x + ceDelta n) ^ (-(1 / 2 : ℝ)) - x ^ (-(1 / 2 : ℝ)) := by
        dsimp [ceG]; rw [max_eq_left hx.1.le]; ring
      rw [hdiff]
    have hnorm_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(uSeq n).weightedSecondDerivL - xi0‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Continuous.tendsto Real.continuous_sqrt 0 |>.comp hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_lim
  have hu0_xi : u₀.weightedSecondDerivL = xi0 :=
    tendsto_nhds_unique
      ((DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ)).continuous.tendsto u₀ |>.comp hu₀)
      hxi0_tend
  have hu0_curv_ae : (u₀.weightedCurvatureL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 4 + (4 / 3) * x ^ ((3 : ℝ) / 2) := by
    have hcurv := DegenerateH2.weightedCurvatureL_ae_eq u₀.toDegenerateH2L
    rw [← DegenerateH2Clamped.weightedCurvatureL_eq u₀,
      ← DegenerateH2Clamped.weightedSecondDerivL_eq u₀] at hcurv
    filter_upwards [hcurv,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hu0_xi),
      hxi0_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hc h1 h2 hx
    rw [hc, h1, h2]
    dsimp only [xi0Fun]
    have hx0 : 0 < x := hx.1
    simp only [hx, ↓reduceIte]
    rw [← mul_assoc, Real.mul_self_sqrt (hσ.nonneg_of_mem_Icc (Ioo_subset_Icc_self hx))]
    dsimp only [σ]
    rw [degPowerWeight_of_nonneg 4 (1 / 2) hx0.le]
    have hp1 : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0]; norm_num
    have hp2 : x ^ (1 / 2 : ℝ) * x = x ^ ((3 : ℝ) / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]; norm_num
    calc
      4 * x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ)) + x / 3)
        = 4 * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) + (4 / 3) * (x ^ (1 / 2 : ℝ) * x) := by ring
      _ = 4 + (4 / 3) * x ^ ((3 : ℝ) / 2) := by rw [hp1, hp2]; ring
  obtain ⟨M, hM_rep, hM_val, hM_grad⟩ := exists_w1h1_of_contDiff_rd contDiff_one_moment_model
  have hM_eq : TauCeti.W1p.value M = u₀.weightedCurvatureL := by
    apply Lp.ext
    filter_upwards [hM_val, hu0_curv_ae, ae_restrict_mem measurableSet_Ioo] with x hm hc hx
    rw [hm, hc, max_eq_left hx.1.le]
  let fFlx : ℝ → ℝ := fun x ↦ -(x ^ 2 / 6)
  have hfFlx_cd : ContDiff ℝ 1 fFlx := ((contDiff_id.pow 2).div_const 6).neg
  obtain ⟨flux, _, hflx_val, _⟩ := exists_w1h1_of_contDiff_rd hfFlx_cd
  have hM_deriv : deriv (fun x : ℝ ↦ (4 : ℝ) + (4 / 3) * max x 0 ^ ((3 : ℝ) / 2)) =
      fun x : ℝ ↦ 2 * max x 0 ^ ((1 : ℝ) / 2) := by
    ext x
    have h := (((hasDerivAt_max_zero_rpow_rd (by norm_num : (1 : ℝ) < 3 / 2) x).const_mul
      (4 / 3)).const_add 4).deriv
    rw [h]; norm_num; ring
  have hflx_eq : TauCeti.W1p.value flux =
      TauCeti.W1p.gradient M - mulAxialL (axialForceConst 1) u₀.derivL := by
    apply Lp.ext
    filter_upwards [hflx_val,
      Lp.coeFn_sub (TauCeti.W1p.gradient M) (mulAxialL (axialForceConst 1) u₀.derivL),
      hM_grad, coeFn_mulAxialL (axialForceConst 1) u₀.derivL, hu0_du_ae,
      ae_restrict_mem measurableSet_Ioo] with x hf hsub hmg hma hdu hx
    rw [hf, hsub, Pi.sub_apply, hmg, hM_deriv, hma, hdu]
    dsimp only [fFlx]
    rw [max_eq_left hx.1.le]
    have hq1 : qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x) = 1 := by
      rw [qRep_axialForceConst_apply]
    rw [hq1]
    ring
  refine ⟨u₀, InQSigmaQZero.intro M flux hM_eq hflx_eq, ?_⟩
  rw [inQSigma_iff]
  rintro ⟨M₁, M₁', hM₁, hM₁'⟩
  have hM₁_val : TauCeti.W1p.value M₁ = u₀.weightedCurvatureL := by
    simpa only [BeamH2Zero.toDegenerateH2L_toBeamH2L,
      ← DegenerateH2Clamped.weightedCurvatureL_eq] using hM₁
  have hM₁_eq : M₁ = M := TauCeti.W1p.ext_value (hM₁_val.trans hM_eq.symm)
  rw [hM₁_eq] at hM₁'
  have hM₁'_cont : ContinuousOn
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁' (projIcc 0 1 zero_le_one x))
      (Icc (0 : ℝ) 1) :=
    ((TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁').continuous.comp
      continuous_projIcc).continuousOn
  have hmod_cont : ContinuousOn (fun x : ℝ ↦ 2 * max x 0 ^ (1 / 2 : ℝ)) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr (by norm_num))).continuousOn
  have hae_rep :
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁' (projIcc 0 1 zero_le_one x))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ 2 * max x 0 ^ (1 / 2 : ℝ) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one M₁',
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hM₁'),
      hM_grad] with x hrep hval hm
    rw [← hrep, hval, hm, hM_deriv]
  have heq_on : Set.EqOn
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁' (projIcc 0 1 zero_le_one x))
      (fun x : ℝ ↦ 2 * max x 0 ^ (1 / 2 : ℝ)) (Icc (0 : ℝ) 1) :=
    (Measure.eqOn_open_of_ae_eq hae_rep isOpen_Ioo (hM₁'_cont.mono Ioo_subset_Icc_self)
      (hmod_cont.mono Ioo_subset_Icc_self)).of_subset_closure hM₁'_cont hmod_cont
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hgrad_ae : (TauCeti.W1p.gradient M₁' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one M₁'] with x hd hx
    have hx0 : 0 < x := hx.1
    have hd1 := hd (by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self hx)
    have hnhds :
        (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁'
          (projIcc 0 1 zero_le_one t)) =ᶠ[𝓝 x] fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      simpa [max_eq_left ht.1.le] using heq_on (Ioo_subset_Icc_self ht)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ)) (x ^ (-(1 / 2 : ℝ))) x := by
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := (1 / 2 : ℝ))).const_mul 2
      refine hpow.congr_deriv ?_
      norm_num [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
    exact hd1.unique (hd2.congr_of_eventuallyEq hnhds)
  have hint_sq : IntegrableOn (fun x ↦ (degPowerWeight 1 1 x)⁻¹) (Ioo (0 : ℝ) 1) volume := by
    refine (lp_integrable_sq (TauCeti.W1p.gradient M₁')).congr ?_
    filter_upwards [hgrad_ae, ae_restrict_mem measurableSet_Ioo] with x hg hx
    have hx0 : 0 < x := hx.1
    rw [hg, degPowerWeight_of_nonneg 1 1 hx0.le, Real.rpow_one, one_mul, sq,
      ← Real.rpow_add hx0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one]
  exact not_integrableOn_inv_degPowerWeight_one one_pos hint_sq

end CounterexampleWD

/-! ### 4. Case-1 Disproofs of Literal Proposition 1 (`eq:22`, `p1`) -/

section LiteralProp1Disproof

/-- For every admissible control-gain tuple under `(WD)` with `σ(x) = 4 x^{1/2}` and `q(x) = 1`,
there exists `F ∈ ℋ` for which no solution `U ∈ D_lit(𝔸)` of `(I - 𝔸_lit) U = F` exists with
`U.u ∈ Q_{σ,0}(0, 1)`. -/
theorem prop1_literal_surjectivity_disproof_at
    {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
    (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    let hwd : IsWeaklyDegenerate (degPowerWeight 4 (1 / 2)) :=
      isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
    let hq := isAdmissibleAxialForce_axialForceConst zero_lt_one
    ∃ F : BeamEnergySpace hwd.isDegenerateWeight (axialForceConst 1) hq κ_b κ_r γ τ
        hκb hκr hγ hτ,
      ¬ ∃ (U : BeamEnergySpace hwd.isDegenerateWeight (axialForceConst 1) hq κ_b κ_r γ τ
            hκb hκr hγ hτ)
          (hU : InLiteralBeamOperatorDomain hwd.isDegenerateWeight (axialForceConst 1) hq
            κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U),
          U - literalBeamOperatorImage hwd.isDegenerateWeight (axialForceConst 1) hq
            κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hU = F := by
  dsimp only
  let hwd : IsWeaklyDegenerate (degPowerWeight 4 (1 / 2)) :=
    isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
  let hσ := hwd.isDegenerateWeight
  let hq := isAdmissibleAxialForce_axialForceConst zero_lt_one
  obtain ⟨u₀, hu₀, hnotQ⟩ := exists_wd_qsigmaqzero_not_qsigma
  have hg' := isAdmissibleControlGains_iff.mp hg
  have hka : 0 < κ_a := hg'.2.2.2.1
  have hkvkd : 0 < κ_v + κ_d := by linarith [neg_abs_le κ_d, hg'.2.2.2.2.2.2.1]
  let e : ℝ := (wRep1 hu₀.flux - κ_b * u₀.evalOneL) / (κ_v + κ_d)
  let s : ℝ := (-wRep1 hu₀.moment - κ_r * u₀.derivOneL) / κ_a
  let φVal : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightVal (contDiff_hermiteRightVal.of_le (by simp))
      hermiteRightVal_zero deriv_hermiteRightVal_zero
  let φSlope : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightSlope
      (contDiff_hermiteRightSlope.of_le (by simp))
      hermiteRightSlope_zero deriv_hermiteRightSlope_zero
  let v₀ : BeamH2Zero hσ := e • φVal + s • φSlope
  have hv₀_ev : v₀.evalOneL = e := by
    simp only [v₀, map_add, map_smul, smul_eq_mul, φVal, φSlope,
      DegenerateH2Clamped.evalOneL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff,
      DegenerateH2.evalOneL_ofContDiff, hermiteRightVal_one, hermiteRightSlope_one]
    ring
  have hv₀_dv : v₀.derivOneL = s := by
    simp only [v₀, map_add, map_smul, smul_eq_mul, φVal, φSlope,
      DegenerateH2Clamped.derivOneL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff,
      DegenerateH2.derivOneL_ofContDiff, deriv_hermiteRightVal_one, deriv_hermiteRightSlope_one]
    ring
  let w₀ : W1H1 := w1h1Affine e 0
  let U : BeamEnergySpace hσ (axialForceConst 1) hq κ_b κ_r γ τ hκb hκr hγ hτ :=
    ⟨u₀, v₀.valueL, TauCeti.W1p.value w₀⟩
  have htr : wRep0 w₀ = v₀.evalOneL := by
    rw [wRep0_w1h1Affine, hv₀_ev]
  have hm : -wRep1 hu₀.moment = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL := by
    rw [hv₀_dv]; dsimp only [s]; field_simp [hka.ne']; ring
  have hf : wRep1 hu₀.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL := by
    rw [hv₀_ev, wRep1_w1h1Affine, add_zero]; dsimp only [e]
    have hne := hkvkd.ne'; field_simp; ring
  have hdom : InBeamOperatorDomain hσ (axialForceConst 1) hq
      κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U :=
    InBeamOperatorDomain.intro hu₀ v₀ w₀ rfl rfl htr hm hf
  let A := beamOperator hσ (axialForceConst 1) hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
  let Udom : A.domain := ⟨U, (mem_beamOperator_domain_iff U).mpr hdom⟩
  refine ⟨(Udom : BeamEnergySpace hσ (axialForceConst 1) hq κ_b κ_r γ τ hκb hκr hγ hτ) - A Udom,
    ?_⟩
  rintro ⟨U', hU', hEq⟩
  obtain ⟨hdom', himg'⟩ := inBeamOperatorDomain_of_inLiteral hσ (axialForceConst 1) hq
    κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hU'
  let U'dom : A.domain := ⟨U', (mem_beamOperator_domain_iff U').mpr hdom'⟩
  have hres : (1 : ℝ) • (U'dom : BeamEnergySpace hσ (axialForceConst 1) hq κ_b κ_r γ τ
      hκb hκr hγ hτ) - A U'dom =
      (1 : ℝ) • (Udom : BeamEnergySpace hσ (axialForceConst 1) hq κ_b κ_r γ τ hκb hκr hγ hτ) -
        A Udom := by
    rw [one_smul, one_smul]
    change U' - A ⟨U', (mem_beamOperator_domain_iff U').mpr hdom'⟩ = _
    rw [himg']
    exact hEq
  have hU_eq : U'dom = Udom :=
    (isDissipative_beamOperator (hσ := hσ) (q := axialForceConst 1) (hq := hq)
      (κ_r := κ_r) (κ_v := κ_v) (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d) (γ := γ) (τ := τ)
      (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) hg).smul_sub_injective one_pos hres
  have hu_eq : U'.u = u₀ := congrArg (fun X : A.domain ↦ (X : BeamEnergySpace hσ
    (axialForceConst 1) hq κ_b κ_r γ τ hκb hκr hγ hτ).u) hU_eq
  obtain ⟨_, _, _, _, _, _, _, hqsig, _⟩ := hU'
  rw [hu_eq] at hqsig
  exact hnotQ ((inQSigmaZero_iff_of_isWeaklyDegenerate hwd _).mp hqsig).1

/-- **Case-1 Disproof of literal `Q_{σ,0}` resolvent regularity**: under `(WD)` with positive
axial force `q > 0`, solving `(I - 𝔸) U = F` on the repaired domain does not in general force
`U.u ∈ Q_{σ,0}(0, 1)`. -/
theorem prop1_literal_qsigma_disproof :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
        {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
        (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ),
        IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ →
        ∀ U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain,
          InQSigmaZero (BeamH2Zero.toBeamH2L (U : BeamEnergySpace hσ q hq κ_b κ_r γ τ
            hκb hκr hγ hτ).u)) := by
  intro hall
  let hwd := isWeaklyDegenerate_degPowerWeight (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let hσ := hwd.isDegenerateWeight
  let hq := isAdmissibleAxialForce_axialForceConst zero_lt_one
  have hg : IsAdmissibleControlGains 0 2 0 1 1 1 (3 / 2) := by
    rw [isAdmissibleControlGains_iff]; norm_num
  have h1 := prop1_literal_surjectivity_disproof_at le_rfl le_rfl
    (by norm_num : (0 : ℝ) < 3 / 2) one_pos hg
  obtain ⟨F, hF⟩ := h1
  obtain ⟨U, hU⟩ := surjective_id_sub_beamOperator (hσ := hσ) (q := axialForceConst 1) (hq := hq)
    (κ_r := 0) (κ_v := 2) (κ_b := 0) (κ_a := 1) (κ_d := 1) (γ := 3 / 2) (τ := 1)
    (hκb := le_rfl) (hκr := le_rfl) (hγ := by norm_num) (hτ := one_pos) hg F
  have hqsig := hall hσ hq le_rfl le_rfl (by norm_num) one_pos hg U
  let hdom := (mem_beamOperator_domain_iff _).mp U.2
  let hu := hdom.inQSigmaQZero
  let v₀ := hdom.velocityH2
  let w₀ := hdom.delayH1
  have hqsig1 : InQSigma (BeamH2Zero.toBeamH2L (U : BeamEnergySpace hσ (axialForceConst 1) hq
      0 0 (3 / 2) 1 le_rfl le_rfl (by norm_num) one_pos).u) :=
    ((inQSigmaZero_iff_of_isWeaklyDegenerate hwd _).mp hqsig).1
  rw [inQSigma_iff] at hqsig1
  obtain ⟨M₁, M₁', hM₁, hM₁'⟩ := hqsig1
  have hM₁_val : TauCeti.W1p.value M₁ = (U : BeamEnergySpace hσ (axialForceConst 1) hq
      0 0 (3 / 2) 1 le_rfl le_rfl (by norm_num) one_pos).u.weightedCurvatureL := by
    simpa only [BeamH2Zero.toDegenerateH2L_toBeamH2L,
      ← DegenerateH2Clamped.weightedCurvatureL_eq] using hM₁
  have hM₁_eq : hu.moment = M₁ := hu.moment_eq hM₁_val
  let U' : BeamEnergySpace hσ (axialForceConst 1) hq 0 0 (3 / 2) 1 le_rfl le_rfl
      (by norm_num) one_pos := U
  have hflx_rep1 : wRep1 hu.flux = wRep1 M₁' -
      qAt1 (axialForceConst 1) * U'.u.derivOneL := by
    have hflx_cont : ContinuousOn
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one hu.flux
          (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
      ((TauCeti.W1p.intervalRepresentativeL zero_lt_one hu.flux).continuous.comp
        continuous_projIcc).continuousOn
    have hrhs_cont : ContinuousOn
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁' (projIcc 0 1 zero_le_one x) -
          qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x) * U'.u.derivRep x)
        (Ioc (0 : ℝ) 1) := by
      have hM'c : ContinuousOn
          (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁'
            (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
        ((TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁').continuous.comp
          continuous_projIcc).continuousOn
      have hqc : ContinuousOn
          (fun x ↦ qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x)) (Ioc (0 : ℝ) 1) :=
        ((qRep (axialForceConst 1)).continuous.comp continuous_projIcc).continuousOn
      have hduc : ContinuousOn U'.u.derivRep (Ioc (0 : ℝ) 1) := by
        rw [DegenerateH2Clamped.derivRep_def]
        exact DegenerateH2.continuousOn_derivRep_Ioc _
      exact hM'c.sub (hqc.mul hduc)
    have hflx_sub : (TauCeti.W1p.value hu.flux : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ TauCeti.W1p.value M₁' x -
          qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x) * U'.u.derivL x := by
      have hlp : TauCeti.W1p.value hu.flux = TauCeti.W1p.value M₁' -
          mulAxialL (axialForceConst 1) U'.u.derivL := by
        rw [hu.value_flux, hM₁_eq, ← hM₁']
      filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hlp),
        Lp.coeFn_sub (TauCeti.W1p.value M₁') (mulAxialL (axialForceConst 1) U'.u.derivL),
        coeFn_mulAxialL (axialForceConst 1) U'.u.derivL] with x h1 h2 h3
      rw [h1, h2, Pi.sub_apply, h3]
    have hae_eq :
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one hu.flux
            (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁'
            (projIcc 0 1 zero_le_one x) -
            qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x) * U'.u.derivRep x := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one hu.flux,
        hflx_sub, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one M₁',
        beamH2Zero_derivL_ae_eq_derivRep U'.u] with x hx1 hx2 hx3 hx4
      rw [← hx1, hx2, hx3, hx4]
    have hpt := (Measure.eqOn_open_of_ae_eq hae_eq isOpen_Ioo
      (hflx_cont.mono Ioo_subset_Ioc_self)
      (hrhs_cont.mono Ioo_subset_Ioc_self)).of_subset_closure
      hflx_cont hrhs_cont Ioo_subset_Ioc_self
      (by rw [closure_Ioo zero_ne_one]; exact Ioc_subset_Icc_self)
    have h1 := hpt (right_mem_Ioc.mpr zero_lt_one)
    simp only [projIcc_right zero_le_one] at h1
    rw [wRep1_apply, wRep1_apply, qAt1_apply]
    have hd1 : U'.u.derivRep 1 = U'.u.derivOneL := by
      rw [DegenerateH2Clamped.derivRep_apply, DegenerateH2Clamped.derivOneL_eq]
      exact DegenerateH2.derivRep_one _
    rwa [← hd1]
  have hacc_eq : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1, (-TauCeti.W1p.gradient hu.flux) x * (φ : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.value M₁' x - qRep (axialForceConst 1) (projIcc 0 1 zero_le_one x) *
            U'.u.derivL x) * deriv (φ : ℝ → ℝ) x := by
    intro φ
    have hibp := integral_w1h1_gradient_mul_testFunction hu.flux φ
    have hneg : ∫ x in Ioo (0 : ℝ) 1, (-TauCeti.W1p.gradient hu.flux) x * (φ : ℝ → ℝ) x =
        -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.flux x * (φ : ℝ → ℝ) x := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient hu.flux)] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    rw [hneg, hibp, neg_neg]
    refine integral_congr_ae ?_
    have hlp : TauCeti.W1p.value hu.flux = TauCeti.W1p.value M₁' -
        mulAxialL (axialForceConst 1) U'.u.derivL := by
      rw [hu.value_flux, hM₁_eq, ← hM₁']
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hlp),
      Lp.coeFn_sub (TauCeti.W1p.value M₁') (mulAxialL (axialForceConst 1) U'.u.derivL),
      coeFn_mulAxialL (axialForceConst 1) U'.u.derivL] with x h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]
  have hU_lit : InLiteralBeamOperatorDomain hσ (axialForceConst 1) hq 0 2 0 1 1 (3 / 2) 1
      le_rfl le_rfl (by norm_num) one_pos U' :=
    ⟨M₁, M₁', v₀, w₀, -TauCeti.W1p.gradient hu.flux, hM₁_val, hM₁', hqsig,
      hdom.value_velocityH2, hdom.value_delayH1, hacc_eq, hdom.delay_trace_zero,
      by rw [← hM₁_eq]; exact hdom.moment_trace_one, by rw [← hflx_rep1]; exact hdom.flux_trace_one⟩
  refine hF ⟨U', hU_lit, ?_⟩
  rw [← hU]
  obtain ⟨hdom', himg'⟩ := inBeamOperatorDomain_of_inLiteral hσ (axialForceConst 1) hq
    0 2 0 1 1 (3 / 2) 1 le_rfl le_rfl (by norm_num) one_pos hU_lit
  have hSub : ⟨U', (mem_beamOperator_domain_iff _).mpr hdom'⟩ = U := Subtype.ext rfl
  rw [← himg', hSub]

/-- **Case-1 Disproof of literal Proposition 1 (`\label{p1}`, `eq:22`, `a2.tex:620`)**:
`(I - 𝔸_lit)` is not surjective onto `ℋ` on the literal `Q_{σ,0}(0, 1)` operator domain. -/
theorem prop1_literal_surjectivity_disproof :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
        {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
        (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ),
        IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ →
        ∀ F : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ,
          ∃ (U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ)
            (hU : InLiteralBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ
              hκb hκr hγ hτ U),
            U - literalBeamOperatorImage hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ
              hκb hκr hγ hτ hU = F) := by
  intro hall
  let hwd := isWeaklyDegenerate_degPowerWeight (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hg : IsAdmissibleControlGains 0 2 0 1 1 1 (3 / 2) := by
    rw [isAdmissibleControlGains_iff]; norm_num
  have h1 := prop1_literal_surjectivity_disproof_at le_rfl le_rfl
    (by norm_num : (0 : ℝ) < 3 / 2) one_pos hg
  obtain ⟨F, hF⟩ := h1
  exact hF (hall hwd.isDegenerateWeight (isAdmissibleAxialForce_axialForceConst zero_lt_one)
    le_rfl le_rfl (by norm_num) one_pos hg F)

end LiteralProp1Disproof

end Papers.arxiv_2512_18179
end
