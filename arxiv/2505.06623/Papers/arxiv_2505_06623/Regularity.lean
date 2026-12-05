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

public import Papers.arxiv_2505_06623.ExistenceUniqueness
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Galerkin higher-regularity energy estimate (Section 5)

This file formalizes the Galerkin $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ energy
estimate (`(5.1)`–`(5.2)`, `\label{e36}`–`\label{e37}`) in Section 5 of Kouma et al., *Analysis of
the weak formulation of a coupled nonlinear parabolic system modeling a heat exchanger*
(`arXiv:2505.06623`): when $\hat{\mathbf{U}}_0 \in \mathcal{V}$, testing the Galerkin equations
with $\partial_t \hat{\mathbf{U}}^m(t)$ and splitting $\mathcal{A} = \mathcal{B} + \mathcal{C}$
yields uniform bounds on $\sup_{0 \le t \le T} \|\hat{\mathbf{U}}^m(t)\|_{\mathcal{V}}^2$ and
$\int_0^T \|\partial_t(\iota \hat{\mathbf{U}}^m(t))\|_{\mathbb{H}_2}^2\,dt$ independent of $m$.

## Main declarations

* `Papers.«arxiv-2505.06623».galerkinApprox_regularity_est`: uniform Galerkin
  $L^\infty(\mathcal{V}) \cap H^1(\mathbb{H}_2)$ bound `(5.2)` (`\label{e37}`).

## Source correspondence

* Section 5 (`kouma_projet2.tex`, lines 678–718): Galerkin regularity estimates `(5.1)`–`(5.2)`
  (`\label{e36}`, `\label{e37}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped InnerProductSpace ENNReal Distributions ContDiff Topology

namespace Papers.arxiv_2505_06623

/-! ### Part 1: Galerkin $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ estimate -/

private theorem galerkin_init_V_norm_sq_le {C : HeatExchangerCoeff} (B : JointGalerkinBasis C)
    (m : ℕ) (U₀ : RegionProd C) (c0 : Region × Fin m → ℝ)
    (hc0 : ∀ (α : Region) (j : Fin m),
      c0 (α, j) = opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α j.1))) α) :
    ‖galerkinTrialMap B m c0‖ ^ 2 ≤ ‖U₀‖ ^ 2 := by
  let w₀ : RegionProd C := galerkinTrialMap B m c0
  have horth_H2 : ∀ p : Region × Fin m,
      ⟪B.h2Basis (p.1, p.2.1), embedV C (U₀ - w₀)⟫_ℝ = 0 := by
    intro p
    have hw0 : ⟪B.h2Basis (p.1, p.2.1), embedV C w₀⟫_ℝ = c0 p := by
      have h1 := embedV_galerkinTrialMap_inner B m c0 (Pi.single p 1)
      rw [galerkinTrialMap_single, B.embed_single_eq] at h1
      rw [Finset.sum_eq_single p] at h1
      · simpa [real_inner_comm] using h1
      · intro q _ hqp; simp [hqp]
      · intro hmem; exact (hmem (Finset.mem_univ p)).elim
    have hU0 : ⟪B.h2Basis (p.1, p.2.1), embedV C U₀⟫_ℝ = c0 p := by
      rw [hc0 p.1 p.2, ← B.embed_single_eq, PiLp.inner_apply, Finset.sum_eq_single p.1]
      · simp [opL_apply, real_inner_comm]
      · intro β _ hβα; simp [singleV_apply_ne C hβα]
      · intro hmem; exact (hmem (Finset.mem_univ p.1)).elim
    rw [map_sub, inner_sub_right, hU0, hw0, sub_self]
  have horth_V : ⟪w₀, U₀ - w₀⟫_ℝ = 0 := by
    change ⟪∑ p : Region × Fin m, c0 p • singleV C p.1 (B.eigvec p.1 p.2.1), U₀ - w₀⟫_ℝ = 0
    rw [sum_inner]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    have hipV : ⟪singleV C p.1 (B.eigvec p.1 p.2.1), U₀ - w₀⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single p.1]
      · simp only [singleV_apply_same]
        rw [B.inner_eigvec_eq]
        have heq_emb : RegionSpace.toL2 (B.eigvec p.1 p.2.1) =
            (B.h2Basis (p.1, p.2.1)).ofLp p.1 := by
          have h := congrFun (congrArg WithLp.ofLp (B.embed_single_eq p.1 p.2.1)) p.1
          simpa [embedV_apply, singleV_apply_same] using h
        have hip2 : ⟪B.h2Basis (p.1, p.2.1), embedV C (U₀ - w₀)⟫_ℝ =
            ⟪(B.h2Basis (p.1, p.2.1)).ofLp p.1, ((embedV C) (U₀ - w₀)).ofLp p.1⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single p.1]
          · intro β _ hβp
            have hb0 : (B.h2Basis (p.1, p.2.1)).ofLp β = 0 := by
              have := congrFun (congrArg WithLp.ofLp (B.embed_single_eq p.1 p.2.1)) β
              simp only [embedV_apply, singleV_apply_ne C hβp, map_zero] at this
              exact this.symm
            rw [hb0, inner_zero_left]
          · intro hmem; exact (hmem (Finset.mem_univ p.1)).elim
        rw [heq_emb, ← embedV_apply, ← hip2, horth_H2 p, mul_zero]
      · intro β _ hβp; simp [singleV_apply_ne C hβp]
      · intro hmem; exact (hmem (Finset.mem_univ p.1)).elim
    rw [hipV, mul_zero]
  have hpyth : ‖U₀‖ ^ 2 = ‖w₀‖ ^ 2 + ‖U₀ - w₀‖ ^ 2 := by
    have hsum : w₀ + (U₀ - w₀) = U₀ := add_sub_cancel w₀ U₀
    conv_lhs => rw [← hsum]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm w₀ (U₀ - w₀), horth_V, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  linarith [sq_nonneg ‖U₀ - w₀‖]

/-- **Galerkin regularity estimate (`(5.1)`–`(5.2)`, `\label{e36}`–`\label{e37}`)**:
When $\hat{\mathbf{U}}_0 \in \mathcal{V}$ and $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, there exists
a uniform constant $C_{\mathrm{gal}} > 0$ independent of $m$, $\hat{\mathbf{U}}_0$, and
$\mathbb{S}$ such that every $m$-mode Carathéodory Galerkin approximation $\hat{\mathbf{U}}^m$
on $[0,T]$ satisfies
$\|\hat{\mathbf{U}}^m(t)\|_{\mathcal{V}}^2 \le
C_{\mathrm{gal}} \bigl(\|\hat{\mathbf{U}}_0\|_{\mathcal{V}}^2 +
\int_0^T \|\mathbb{S}(s)\|_{\mathbb{H}_2}^2\,ds\bigr)$
for all $t \in [0,T]$, and
$\int_0^T \|\partial_t(\iota \hat{\mathbf{U}}^m(t))\|_{\mathbb{H}_2}^2\,dt \le
C_{\mathrm{gal}} \bigl(\|\hat{\mathbf{U}}_0\|_{\mathcal{V}}^2 +
\int_0^T \|\mathbb{S}(s)\|_{\mathbb{H}_2}^2\,ds\bigr)$. -/
theorem galerkinApprox_regularity_est (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    {T : ℝ} (hT : 0 < T) :
    ∃ C_gal : ℝ, 0 < C_gal ∧ ∀ {S : ℝ → H2Space}
      (_ : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) (U₀ : RegionProd C)
      (m : ℕ) (c : C(Icc (0 : ℝ) T, Region × Fin m → ℝ)),
      let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
      AbsolutelyContinuousOnInterval cExt 0 T →
      (∀ (α : Region) (j : Fin m),
        c ⟨0, left_mem_Icc.2 hT.le⟩ (α, j) =
          opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α j.1))) α) →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) =
          galerkinSource B m S t) →
      let Um : ℝ → RegionProd C := fun t => galerkinTrialMap B m (cExt t)
      let dw : ℝ → H2Space := fun t => embedV C (galerkinTrialMap B m (deriv cExt t))
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖Um t‖ ^ 2 ≤ C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
      (∫ t in (0 : ℝ)..T, ‖dw t‖ ^ 2 ≤
        C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hapriori⟩ := galerkinApprox_apriori_est C B hT
  let cmin := C.vNormMin
  have hcmin : 0 < cmin := C.vNormMin_pos
  let Kconv := 4 * max C.convFluid C.convGas * Real.sqrt cmin⁻¹
  let Kcoup := 8 * C.exchangeMax * ‖embedV C‖
  let Ktot := Kconv + Kcoup
  let CV := C₀ * max 1 (‖embedV C‖ ^ 2)
  let C_gal := 2 * (1 + Ktot ^ 2 * CV + 1)
  refine ⟨C_gal, by positivity, fun {S} hS U₀ m c hc_ac hc0 hode => ?_⟩
  dsimp only
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
  let Um : ℝ → RegionProd C := fun t => galerkinTrialMap B m (cExt t)
  let dUm : ℝ → RegionProd C := fun t => galerkinTrialMap B m (deriv cExt t)
  let dw : ℝ → H2Space := fun t => embedV C (dUm t)
  have hcExt_cont : Continuous cExt := c.continuous.Icc_extend'
  have hUm_cont : Continuous Um := (galerkinTrialMap B m).continuous.comp hcExt_cont
  have hderiv_memLp : MemLp (deriv cExt) 2 μ := memLp_deriv_of_galerkinODE C B hT m hS c hode
  have hdw_memLp : MemLp dw 2 μ :=
    ((embedV C).comp (galerkinTrialMap B m)).comp_memLp' hderiv_memLp
  have hS_sq_ii : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => ‖S s‖ ^ 2) volume 0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (IntegrableOn.mono_set hS.norm.integrable_sq (Ioo_subset_Ioo_right ht.2))
  have hdw_sq_ii : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => ‖dw s‖ ^ 2) volume 0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (IntegrableOn.mono_set hdw_memLp.norm.integrable_sq (Ioo_subset_Ioo_right ht.2))
  have hgal_dt_ae : ∀ᵐ t ∂μ,
      ‖dw t‖ ^ 2 + coupledOp C (Um t) (dUm t) = ⟪S t, dw t⟫_ℝ := by
    filter_upwards [hode] with t ht_ode
    have hlin : ∀ q : Region × Fin m,
        ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
          coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1)) =
        ⟪S t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by
      intro ⟨α, i⟩
      have hi := congrFun ht_ode (α, i)
      simp only [Pi.add_apply] at hi
      have hm : ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single (α, i) 1))⟫_ℝ =
          deriv cExt t (α, i) := by
        rw [embedV_galerkinTrialMap_inner, Finset.sum_eq_single (α, i)]
        · simp
        · intro q _ hq; simp [hq]
        · intro hmem; exact (hmem (Finset.mem_univ (α, i))).elim
      have hmat : coupledOp C (Um t) (galerkinTrialMap B m (Pi.single (α, i) 1)) =
          Matrix.mulVec (galerkinMatrix C B m) (cExt t) (α, i) := by
        rw [galerkinTrialMap_single]
        exact coupledOp_galerkinTrialMap_single C B m (cExt t) α i
      have hrhs : ⟪S t, embedV C (galerkinTrialMap B m (Pi.single (α, i) 1))⟫_ℝ =
          galerkinSource B m S t (α, i) := by
        rw [galerkinTrialMap_single, PiLp.inner_apply, Finset.sum_eq_single α]
        · simp [galerkinSource_apply, opL_apply]
        · intro β _ hβα; simp [singleV_apply_ne C hβα]
        · intro hmem; exact (hmem (Finset.mem_univ α)).elim
      rw [hm, hmat, hrhs]
      exact hi
    have hv_decomp : deriv cExt t = ∑ q : Region × Fin m, deriv cExt t q • Pi.single q 1 := by
      ext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · intro hmem; exact (hmem (Finset.mem_univ q)).elim
    have hdw_eq : dw t = ∑ q : Region × Fin m,
        deriv cExt t q • embedV C (galerkinTrialMap B m (Pi.single q 1)) := by
      change embedV C (galerkinTrialMap B m (deriv cExt t)) = _
      conv_lhs => rw [hv_decomp]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul]
    have h1 : ⟪dw t, dw t⟫_ℝ =
        ∑ q : Region × Fin m, deriv cExt t q *
          ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by
      calc ⟪dw t, dw t⟫_ℝ
          = ⟪∑ q : Region × Fin m,
              deriv cExt t q • embedV C (galerkinTrialMap B m (Pi.single q 1)), dw t⟫_ℝ := by
              rw [hdw_eq]
        _ = ∑ q : Region × Fin m, deriv cExt t q *
              ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have h2 : coupledOp C (Um t) (dUm t) =
        ∑ q : Region × Fin m, deriv cExt t q *
          coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1)) := by
      have hdUm_eq : dUm t = ∑ q : Region × Fin m,
          deriv cExt t q • galerkinTrialMap B m (Pi.single q 1) := by
        change galerkinTrialMap B m (deriv cExt t) = _
        conv_lhs => rw [hv_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => map_smul _ _ _
      rw [hdUm_eq, map_sum]
      refine Finset.sum_congr rfl fun q _ => map_smul _ _ _
    have h3 : ⟪S t, dw t⟫_ℝ =
        ∑ q : Region × Fin m, deriv cExt t q *
          ⟪S t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by
      rw [hdw_eq, inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_right]
    rw [← real_inner_self_eq_norm_sq, h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := hlin q
    calc deriv cExt t q * ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
          deriv cExt t q * coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1))
        = deriv cExt t q * (⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
            coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1))) := by ring
      _ = deriv cExt t q * ⟪S t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by rw [hq]
  have hsplit_bound : ∀ t : ℝ,
      ⟪Um t, dUm t⟫_ℝ - Ktot * ‖Um t‖ * ‖dw t‖ ≤ coupledOp C (Um t) (dUm t) := by
    intro t
    rw [coupledOp_apply]
    have hinner_sum : ∑ α : Region, ⟪Um t α, dUm t α⟫_ℝ = ⟪Um t, dUm t⟫_ℝ := by
      rw [PiLp.inner_apply]
    have hconv_bound :
        |∑ α : Region, convectionSpeed C α *
          ∫ x in Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x| ≤
          Kconv * ‖Um t‖ * ‖dw t‖ := by
      calc |∑ α : Region, convectionSpeed C α *
              ∫ x in Ioo (0 : ℝ) 1,
                TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x|
          ≤ ∑ α : Region, |convectionSpeed C α *
              ∫ x in Ioo (0 : ℝ) 1,
                TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Region, (max C.convFluid C.convGas * Real.sqrt cmin⁻¹) *
              ‖Um t‖ * ‖dw t‖ := by
            refine Finset.sum_le_sum fun α _ => ?_
            have hcs_le : |convectionSpeed C α| ≤ max C.convFluid C.convGas := by
              cases α <;>
                simp [convectionSpeed_f, convectionSpeed_s, convectionSpeed_g, convectionSpeed_p,
                  abs_of_pos C.convFluid_pos, abs_of_pos C.convGas_pos, C.convFluid_pos.le,
                  C.convGas_pos.le]
            have hint_le : |∫ x in Ioo (0 : ℝ) 1,
                TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x| ≤
                ‖TauCeti.W1p.gradient (Um t α).val.1‖ * ‖TauCeti.W1p.value (dUm t α).val.1‖ :=
              abs_integral_mul_le_norm_mul _ _
            have hgrad_le : ‖TauCeti.W1p.gradient (Um t α).val.1‖ ≤
                Real.sqrt cmin⁻¹ * ‖Um t‖ := by
              have hlow := RegionSpace.lower_norm_sq (Um t α)
              have hval_sq : ‖(Um t α).val.1‖ ^ 2 ≤ (Real.sqrt cmin⁻¹ * ‖Um t α‖) ^ 2 := by
                have h1 : ‖(Um t α).val‖ ^ 2 ≤ cmin⁻¹ * ‖Um t α‖ ^ 2 := by
                  rw [inv_mul_eq_div, le_div_iff₀ hcmin]
                  simpa [mul_comm, cmin] using hlow
                calc ‖(Um t α).val.1‖ ^ 2 ≤ cmin⁻¹ * ‖Um t α‖ ^ 2 := h1
                  _ = (Real.sqrt cmin⁻¹ * ‖Um t α‖) ^ 2 := by
                      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hcmin.le)]
              have h1 : ‖(Um t α).val.1‖ ≤ Real.sqrt cmin⁻¹ * ‖Um t α‖ :=
                (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hval_sq
              have h2 : ‖TauCeti.W1p.gradient (Um t α).val.1‖ ≤ ‖(Um t α).val.1‖ :=
                TauCeti.W1p.norm_gradient_le _
              have h3 : ‖Um t α‖ ≤ ‖Um t‖ := PiLp.norm_apply_le (Um t) α
              calc ‖TauCeti.W1p.gradient (Um t α).val.1‖
                  ≤ ‖(Um t α).val.1‖ := h2
                _ ≤ Real.sqrt cmin⁻¹ * ‖Um t α‖ := h1
                _ ≤ Real.sqrt cmin⁻¹ * ‖Um t‖ := by gcongr
            have hval_le : ‖TauCeti.W1p.value (dUm t α).val.1‖ ≤ ‖dw t‖ := by
              have h1 : TauCeti.W1p.value (dUm t α).val.1 = dw t α := by
                simpa [dw, embedV_apply] using (RegionSpace.toL2_apply (dUm t α)).symm
              rw [h1]
              exact PiLp.norm_apply_le (dw t) α
            have hmax_nn : 0 ≤ max C.convFluid C.convGas :=
              le_max_of_le_left C.convFluid_pos.le
            rw [abs_mul]
            calc |convectionSpeed C α| *
                  |∫ x in Ioo (0 : ℝ) 1,
                    TauCeti.W1p.gradient (Um t α).val.1 x *
                      TauCeti.W1p.value (dUm t α).val.1 x|
                ≤ (max C.convFluid C.convGas) *
                    (‖TauCeti.W1p.gradient (Um t α).val.1‖ *
                      ‖TauCeti.W1p.value (dUm t α).val.1‖) := by gcongr
              _ ≤ (max C.convFluid C.convGas) *
                    ((Real.sqrt cmin⁻¹ * ‖Um t‖) * ‖dw t‖) := by gcongr
              _ = (max C.convFluid C.convGas * Real.sqrt cmin⁻¹) * ‖Um t‖ * ‖dw t‖ := by ring
        _ = Kconv * ‖Um t‖ * ‖dw t‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Region.card_eq, nsmul_eq_mul,
              Nat.cast_ofNat, Kconv]
            ring
    have hk_bound : |∑ α : Region, opK C (Um t) (dUm t) α| ≤ Kcoup * ‖Um t‖ * ‖dw t‖ := by
      have hex_nn : 0 ≤ C.exchangeMax := C.exchangeMax_pos.le
      have hex_le : ∀ (j : Fin 6) (α β : Region),
          |∫ x in Ioo (0 : ℝ) 1, C.exchange j x * embedV C (Um t) α x * dw t β x| ≤
            C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ := by
        intro j α β
        have h1 := abs_weighted_l2_integral_le hex_nn
          (exchange_aestronglyMeasurable C j) (exchange_ae_abs_le C j)
          (embedV C (Um t) α) (dw t β)
        have ha : ‖embedV C (Um t) α‖ ≤ ‖embedV C (Um t)‖ := PiLp.norm_apply_le _ α
        have hb : ‖dw t β‖ ≤ ‖dw t‖ := PiLp.norm_apply_le _ β
        calc |∫ x in Ioo (0 : ℝ) 1, C.exchange j x * embedV C (Um t) α x * dw t β x|
            ≤ C.exchangeMax * ‖embedV C (Um t) α‖ * ‖dw t β‖ := h1
          _ ≤ C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ := by gcongr
      have hint_prod : ∀ (j : Fin 6) (a b : L2Space),
          Integrable (fun x => C.exchange j x * a x * b x) mu01 := fun j a b => by
        simpa [mul_assoc] using Integrable.bdd_mul ((Lp.memLp a).integrable_mul (Lp.memLp b))
          (exchange_aestronglyMeasurable C j)
          (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C j)
      have hterm : ∀ α : Region, |opK C (Um t) (dUm t) α| ≤
          2 * C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ := by
        intro α
        have hnn : 0 ≤ C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ := by positivity
        cases α with
        | f =>
          simp only [opK_apply, opKH2_f]
          linarith [hex_le 0 .s .f]
        | s =>
          simp only [opK_apply, opKH2_s]
          have heq : (fun x => (C.exchange 1 x * embedV C (Um t) .f x +
              C.exchange 2 x * embedV C (Um t) .g x) * dw t .s x) =
              (fun x => C.exchange 1 x * embedV C (Um t) .f x * dw t .s x +
                C.exchange 2 x * embedV C (Um t) .g x * dw t .s x) := by funext x; ring
          rw [heq, integral_add (hint_prod 1 _ _) (hint_prod 2 _ _)]
          linarith [abs_add_le
            (∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * embedV C (Um t) .f x * dw t .s x)
            (∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * embedV C (Um t) .g x * dw t .s x),
            hex_le 1 .f .s, hex_le 2 .g .s]
        | g =>
          simp only [opK_apply, opKH2_g]
          have heq : (fun x => (C.exchange 3 x * embedV C (Um t) .s x +
              C.exchange 4 x * embedV C (Um t) .p x) * dw t .g x) =
              (fun x => C.exchange 3 x * embedV C (Um t) .s x * dw t .g x +
                C.exchange 4 x * embedV C (Um t) .p x * dw t .g x) := by funext x; ring
          rw [heq, integral_add (hint_prod 3 _ _) (hint_prod 4 _ _)]
          linarith [abs_add_le
            (∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * embedV C (Um t) .s x * dw t .g x)
            (∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * embedV C (Um t) .p x * dw t .g x),
            hex_le 3 .s .g, hex_le 4 .p .g]
        | p =>
          simp only [opK_apply, opKH2_p]
          linarith [hex_le 5 .g .p]
      calc |∑ α : Region, opK C (Um t) (dUm t) α|
          ≤ ∑ α : Region, |opK C (Um t) (dUm t) α| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Region, 2 * C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ :=
            Finset.sum_le_sum fun α _ => hterm α
        _ = 8 * C.exchangeMax * ‖embedV C (Um t)‖ * ‖dw t‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Region.card_eq, nsmul_eq_mul,
              Nat.cast_ofNat]
            ring
        _ ≤ 8 * C.exchangeMax * (‖embedV C‖ * ‖Um t‖) * ‖dw t‖ := by
            have := (embedV C).le_opNorm (Um t)
            gcongr
        _ = Kcoup * ‖Um t‖ * ‖dw t‖ := by dsimp only [Kcoup]; ring
    have hdecomp : ∑ α : Region, (opA C (Um t) (dUm t) α - opK C (Um t) (dUm t) α) =
        ⟪Um t, dUm t⟫_ℝ +
          (∑ α : Region, convectionSpeed C α *
            ∫ x in Ioo (0 : ℝ) 1,
              TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x) -
          ∑ α : Region, opK C (Um t) (dUm t) α := by
      simp only [opA_apply, formAlpha_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hinner_sum]
    rw [hdecomp]
    have h1 := neg_abs_le (∑ α : Region, convectionSpeed C α *
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient (Um t α).val.1 x * TauCeti.W1p.value (dUm t α).val.1 x)
    have h2 := le_abs_self (∑ α : Region, opK C (Um t) (dUm t) α)
    dsimp only [Ktot]
    nlinarith
  have hpt_ae : ∀ᵐ t ∂μ,
      (1 / 2 : ℝ) * ‖dw t‖ ^ 2 + (1 / 2 : ℝ) * (2 * ⟪Um t, dUm t⟫_ℝ) ≤
        Ktot ^ 2 * ‖Um t‖ ^ 2 + ‖S t‖ ^ 2 := by
    filter_upwards [hgal_dt_ae] with t h1
    have h2 := hsplit_bound t
    have h3 : ⟪S t, dw t⟫_ℝ ≤ ‖S t‖ * ‖dw t‖ := real_inner_le_norm _ _
    have hy1 : 0 ≤ (Ktot * ‖Um t‖ - (1 / 2 : ℝ) * ‖dw t‖) ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ (‖S t‖ - (1 / 2 : ℝ) * ‖dw t‖) ^ 2 := sq_nonneg _
    nlinarith
  have hL2_Um : ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2 ≤
      CV * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    have ha := (hapriori hS (embedV C U₀) m c hc_ac hc0 hode).2.1
    have hemb : ‖embedV C U₀‖ ^ 2 ≤ max 1 (‖embedV C‖ ^ 2) * ‖U₀‖ ^ 2 := by
      calc ‖embedV C U₀‖ ^ 2 ≤ (‖embedV C‖ * ‖U₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((embedV C).le_opNorm U₀) 2
        _ = ‖embedV C‖ ^ 2 * ‖U₀‖ ^ 2 := by ring
        _ ≤ max 1 (‖embedV C‖ ^ 2) * ‖U₀‖ ^ 2 := by gcongr; exact le_max_right _ _
    have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    have h1 : ‖embedV C U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 ≤
        max 1 (‖embedV C‖ ^ 2) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
      nlinarith [le_max_left (1 : ℝ) (‖embedV C‖ ^ 2)]
    calc ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2
        ≤ C₀ * (‖embedV C U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := ha
      _ ≤ C₀ * (max 1 (‖embedV C‖ ^ 2) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hC₀.le
      _ = CV * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by dsimp only [CV]; ring
  have hint_bound : ∀ t ∈ Icc (0 : ℝ) T,
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖dw s‖ ^ 2) + (1 / 2 : ℝ) * ‖Um t‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖U₀‖ ^ 2 +
          (Ktot ^ 2 * CV + 1) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    intro t ht
    have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    let qV : ℝ → ℝ := fun s => ‖Um s‖ ^ 2
    let qV' : ℝ → ℝ := fun s => 2 * ⟪Um s, dUm s⟫_ℝ
    have hqV_cd : ContDiff ℝ 1 (fun x : Region × Fin m → ℝ => ‖galerkinTrialMap B m x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (galerkinTrialMap B m).contDiff
    have hqV_ac : AbsolutelyContinuousOnInterval qV 0 t :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt
        (φ := fun x : Region × Fin m → ℝ => ‖galerkinTrialMap B m x‖ ^ 2)
        (hc_ac.mono hsub_uIcc) fun _ _ => hqV_cd.contDiffAt
    have hqqV : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt qV (qV' s) s := by
      filter_upwards [(hc_ac.mono hsub_uIcc).boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
        with s hs hmem
      have hc_d : HasDerivAt cExt (deriv cExt s) s := (hs (uIoc_subset_uIcc hmem)).hasDerivAt
      have hU_d : HasDerivAt Um (dUm s) s :=
        (galerkinTrialMap B m).hasFDerivAt.comp_hasDerivAt s hc_d
      simpa [qV, qV', real_inner_self_eq_norm_sq, real_inner_comm (Um s), two_mul] using
        hU_d.inner ℝ hU_d
    have hftc := hqV_ac.integral_eq_sub_of_ae_hasDerivAt hqqV
    have hqV'_ii : IntervalIntegrable qV' volume 0 t :=
      hqV_ac.intervalIntegrable_of_ae_hasDerivAt hqqV
    have hi_lhs1 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * ‖dw s‖ ^ 2) volume 0 t :=
      (hdw_sq_ii t ht).const_mul _
    have hi_lhs2 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * qV' s) volume 0 t :=
      hqV'_ii.const_mul _
    have hi_rhs1 : IntervalIntegrable (fun s => Ktot ^ 2 * ‖Um s‖ ^ 2) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hi_rhs2 : IntervalIntegrable (fun s => ‖S s‖ ^ 2) volume 0 t := hS_sq_ii t ht
    have hmono :
        ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ‖dw s‖ ^ 2 + (1 / 2 : ℝ) * qV' s) ≤
          ∫ s in (0 : ℝ)..t, (Ktot ^ 2 * ‖Um s‖ ^ 2 + ‖S s‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 (hi_lhs1.add hi_lhs2))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 (hi_rhs1.add hi_rhs2))
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hpt_ae)
    rw [intervalIntegral.integral_add hi_lhs1 hi_lhs2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc,
        intervalIntegral.integral_add hi_rhs1 hi_rhs2,
        intervalIntegral.integral_const_mul] at hmono
    have hUm_sub : ∫ s in (0 : ℝ)..t, ‖Um s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ => sq_nonneg _) ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    have hS_sub : ∫ s in (0 : ℝ)..t, ‖S s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ => sq_nonneg _) (hS_sq_ii T (right_mem_Icc.2 hT.le))
    have hcExt0 : cExt 0 = c ⟨0, left_mem_Icc.2 hT.le⟩ :=
      IccExtend_of_mem hT.le c (left_mem_Icc.2 hT.le)
    have h0 : ‖Um 0‖ ^ 2 ≤ ‖U₀‖ ^ 2 := by
      simpa [Um, hcExt0] using
        galerkin_init_V_norm_sq_le B m U₀ (c ⟨0, left_mem_Icc.2 hT.le⟩) hc0
    have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    dsimp only [qV] at hmono
    nlinarith [sq_nonneg Ktot, sq_nonneg ‖U₀‖]
  refine ⟨fun t ht => ?_, ?_⟩
  · have hb := hint_bound t ht
    have hint_nn : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖dw s‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _)
    have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    dsimp only [C_gal]
    nlinarith [sq_nonneg ‖U₀‖]
  · have hb := hint_bound T (right_mem_Icc.2 hT.le)
    have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    dsimp only [C_gal]
    nlinarith [sq_nonneg (‖Um T‖), sq_nonneg ‖U₀‖]

/-- Specialization of `galerkinApprox_regularity_est` to global $C^1$ Galerkin trajectories when
$\mathbb{S} \in C(\mathbb{R}; \mathbb{H}_2)$. -/
theorem galerkinApprox_regularity_est_contDiff (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    {T : ℝ} (hT : 0 < T) :
    ∃ C_gal : ℝ, 0 < C_gal ∧ ∀ {S : ℝ → H2Space} (_ : Continuous S) (U₀ : RegionProd C)
      (m : ℕ) (c : ℝ → Region × Fin m → ℝ),
      (∀ (α : Region) (j : Fin m),
        c 0 (α, j) = opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α j.1))) α) →
      (∀ t : ℝ, deriv c t + Matrix.mulVec (galerkinMatrix C B m) (c t) =
        galerkinSource B m S t) →
      ContDiff ℝ 1 c →
      let Um : ℝ → RegionProd C := fun t => galerkinTrialMap B m (c t)
      let dw : ℝ → H2Space := fun t => embedV C (galerkinTrialMap B m (deriv c t))
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖Um t‖ ^ 2 ≤ C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
      (∫ t in (0 : ℝ)..T, ‖dw t‖ ^ 2 ≤
        C_gal * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by
  obtain ⟨C_gal, hC_gal, hest⟩ := galerkinApprox_regularity_est C B hT
  refine ⟨C_gal, hC_gal, fun {S} hS U₀ m c hc0 hode hc1 => ?_⟩
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) hS.continuousOn
  have hS_memLp : MemLp S 2 μ := by
    refine MemLp.of_bound hS.aestronglyMeasurable MS ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hMS t (Ioo_subset_Icc_self ht)
  let cMap : C(Icc (0 : ℝ) T, Region × Fin m → ℝ) :=
    ⟨(Icc (0 : ℝ) T).domRestrict c, hc1.continuous.continuousOn.domRestrict⟩
  let cExt := IccExtend hT.le cMap
  have hcExt_eq : ∀ t ∈ Icc (0 : ℝ) T, cExt t = c t :=
    fun t ht => by simp [cExt, cMap, IccExtend_of_mem hT.le _ ht]
  have hdc_int : IntegrableOn (deriv c) (Ioo (0 : ℝ) T) volume :=
    ((hc1.continuous_deriv le_rfl).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hw_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => c 0 + ∫ s in (0 : ℝ)..t, deriv c s) (deriv c) 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (c 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hdc_int)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))
  have hae_prim : (fun t => c 0 + ∫ s in (0 : ℝ)..t, deriv c s) =ᵐ[μ] cExt := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (hc1.differentiable one_ne_zero) s)
      ((hc1.continuous_deriv le_rfl).intervalIntegrable 0 t)
    rw [hftc, add_sub_cancel, hcExt_eq t (Ioo_subset_Icc_self ht)]
  have hc_ac : AbsolutelyContinuousOnInterval cExt 0 T :=
    (hw_prim.congr_ae hae_prim).absolutelyContinuousOnInterval hdc_int
      cMap.continuous.Icc_extend'.continuousOn EventuallyEq.rfl hT.le
  have hderiv_eq : ∀ t ∈ Ioo (0 : ℝ) T, deriv cExt t = deriv c t := by
    intro t ht
    have hev : cExt =ᶠ[𝓝 t] c := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hcExt_eq s (Ioo_subset_Icc_self hs)
    exact hev.deriv_eq
  have hc0_map : ∀ (α : Region) (j : Fin m),
      cMap ⟨0, left_mem_Icc.2 hT.le⟩ (α, j) =
        opL (embedV C U₀) (embedV C (singleV C α (B.eigvec α j.1))) α := hc0
  have hode_ae : ∀ᵐ t ∂μ,
      deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) =
        galerkinSource B m S t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hderiv_eq t ht, hcExt_eq t (Ioo_subset_Icc_self ht)]
    exact hode t
  obtain ⟨hpt, hint⟩ := hest hS_memLp U₀ m cMap hc_ac hc0_map hode_ae
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht_eq : IccExtend hT.le cMap t = c t := hcExt_eq t ht
    simpa only [ht_eq] using hpt t ht
  · have hint_eq : ∫ t in (0 : ℝ)..T, ‖embedV C (galerkinTrialMap B m (deriv c t))‖ ^ 2 =
        ∫ t in (0 : ℝ)..T, ‖embedV C (galerkinTrialMap B m (deriv cExt t))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hderiv_eq t ht]
    simpa only [cExt, ← hint_eq] using hint

end Papers.arxiv_2505_06623
